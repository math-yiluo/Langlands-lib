import Langlands.Representation.CuspidalSupport.RationalCuspidalSupportStatement
import Langlands.Representation.CuspidalSupport.SupercuspidalCoefficientCriterionProof
import Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.Representation.CuspidalSupport.RationalJacquetVanishing
import Langlands.Representation.MatrixCoefficient.LawsProof

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme RationalPointFamily Langlands.CuspidalSupport

universe u v w

section Abstract

variable {H : Type u} [Group H]

/-- Trivial-character localization and ordinary coinvariants have the same
vanishing criterion. -/
theorem trivialLocalization_subsingleton_iff {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (N : Subgroup H) :
    Subsingleton (Jacquet.Localization.Coinvariants ρ N 1) ↔
      Subsingleton (Jacquet.Coinvariants ρ N) := by
  change Subsingleton (V ⧸ Jacquet.Localization.relations ρ N 1) ↔
    Subsingleton (V ⧸ Jacquet.relations ρ N)
  rw [Jacquet.Localization.relations_one]

/-- For any standard family, testing proper indices in the normalized functor
is the same as testing ordinary coinvariants whenever one root is absent. -/
theorem isCuspidal_iff_standardCoinvariants [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {R : Type w} [Fintype R]
    (P M U : Finset R → Subgroup H)
    (h : ∀ I, IsSemidirectDecomposition (P I) (M I) (U I))
    (hU : ∀ I, IsClosed (U I : Set H)) (A : SmoothRep.{0, u, v} ℂ H) :
    IsCuspidal P M U h hU A ↔
      ∀ I : Finset R, (∃ α, α ∉ I) → Subsingleton (Jacquet.Coinvariants A.representation (U I)) := by
  constructor
  · rintro hc I ⟨α, hα⟩
    have hI : I ≠ Finset.univ := fun he => hα (he.symm ▸ Finset.mem_univ α)
    exact (trivialLocalization_subsingleton_iff A.representation (U I)).mp (hc ⟨I, hI⟩)
  · intro hc I
    have hI := not_forall.mp (fun hall => I.property (Finset.eq_univ_of_forall hall))
    exact (trivialLocalization_subsingleton_iff A.representation (U I)).mpr (hc I hI)

variable [TopologicalSpace H] [IsTopologicalGroup H]

/-- Right invariance under an open vector stabilizer makes the image of the
support closed in the central quotient, even without a central character. -/
theorem isClosed_coefficientSupportModCenter (A : SmoothRep.{0, u, v} ℂ H)
    (x : A) (ℓ : SmoothDual A.representation) :
    IsClosed (coefficientSupportModCenter A x ℓ) := by
  obtain ⟨K, hK⟩ := A.isSmooth x
  let q := QuotientGroup.mk' (Subgroup.center H)
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro y hy
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center H) y
  have hopen : IsOpen {h : H | g⁻¹ * h ∈ K} :=
    K.isOpen.preimage (continuous_const.mul continuous_id)
  refine ⟨q '' {h : H | g⁻¹ * h ∈ K}, ?_,
    QuotientGroup.isOpenMap_coe _ hopen, ⟨g, by simp, rfl⟩⟩
  rintro _ ⟨h, hh, rfl⟩ ⟨a, ha, he⟩
  change q a = q h at he
  apply hy
  refine ⟨a * (g⁻¹ * h)⁻¹, ?_, ?_⟩
  · have hfix : A.representation (g⁻¹ * h)⁻¹ x = x := hK ⟨_, K.inv_mem hh⟩
    rwa [Function.mem_support, matrixCoefficient_mul, hfix]
  · change q (a * (g⁻¹ * h)⁻¹) = q g
    rw [map_mul, he, map_inv, map_mul, map_inv]
    group

/-- A compact set of representatives bounds the entire projected support. -/
theorem isCompact_coefficientSupportModCenter_of_subset (A : SmoothRep.{0, u, v} ℂ H)
    (x : A) (ℓ : SmoothDual A.representation) {C : Set H} (hC : IsCompact C)
    (hs : Function.support (matrixCoefficient A.representation ℓ.val x) ⊆
      C * (Subgroup.center H : Set H)) : IsCompact (coefficientSupportModCenter A x ℓ) := by
  let q := QuotientGroup.mk' (Subgroup.center H)
  have hc : Continuous q := QuotientGroup.continuous_mk
  refine (hC.image hc).of_isClosed_subset (isClosed_coefficientSupportModCenter A x ℓ) ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨c, hc, z, hz, rfl⟩ := hs hg
  refine ⟨c, hc, ?_⟩
  have hz' : q z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
  change q c = q (c * z)
  rw [map_mul, hz', mul_one]

end Abstract

section Rational

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The intrinsic vanishing conditions agree for the two models of the
coinvariant quotient and the two descriptions of a proper inclusion. -/
theorem hasZeroProperJacquetCoinvariants_iff_properRationalJacquetVanishing
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (rationalPoints G) V) :
    HasZeroProperJacquetCoinvariants ρ ↔ Plancherel.ProperRationalJacquetVanishing ρ := by
  constructor
  · intro hv P U p r hp hproper hr
    exact (trivialLocalization_subsingleton_iff ρ (pointImage (r ≫ p))).mpr
      (hv P U p r hp ((range_ne_top_iff_not_isIso p hp).mp hproper) hr)
  · intro hv P U p r hp hproper hr
    exact (trivialLocalization_subsingleton_iff ρ (pointImage (r ≫ p))).mp
      (hv P U p r hp ((range_ne_top_iff_not_isIso p hp).mpr hproper) hr)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Individual compactness for smooth coefficients on rational points. -/
theorem isCompact_coefficientSupportModCenter (hG : IsConnectedReductive G) :
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := pointTopology
    ∀ (A : SmoothRep.{0, u, v} ℂ (rationalPoints G)), HasZeroProperJacquetCoinvariants A.representation →
      ∀ (x : A) (ℓ : SmoothDual A.representation),
        IsCompact (coefficientSupportModCenter A x ℓ) := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := pointTopology
  let : T2Space F := BruhatTits.localField_t2Space F
  let : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  let : NonarchimedeanGroup (rationalPoints G) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  intro A hv x ℓ
  have hp := (hasZeroProperJacquetCoinvariants_iff_properRationalJacquetVanishing
    A.representation).mp hv
  have hsc := (properRationalJacquetVanishing_iff_isSupercuspidal hG A).mp hp
  obtain ⟨C, hC, hs⟩ := (supercuspidalCoefficientCriterion F G hG A).mp hsc x ℓ.val ℓ.property
  exact isCompact_coefficientSupportModCenter_of_subset A x ℓ hC hs

end Rational

/-- The ordinary standard tests, compact joint coefficient support modulo the
center, and admissibility for irreducibles over a nonarchimedean local field. -/
theorem rationalCuspidalSupport : RationalCuspidalSupportStatement.{u, v, w} := by
  intro F _ _ _ _ G hG
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := pointTopology
  let : T2Space F := BruhatTits.localField_t2Space F
  let : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  let : NonarchimedeanGroup (rationalPoints G) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  intro A
  constructor
  · intro T i hi ν hν
    have := hi.isSplitSubtorus.mono
    have hRoots := relativeRootSystem F G hG T i hi
    let := simpleRelativeRootFintype i hRoots hi.isSplitSubtorus.1 ν
    refine (hasZeroProperJacquetCoinvariants_iff_properRationalJacquetVanishing
      A.representation).trans ?_
    refine (properRationalJacquetVanishing_iff_isCuspidal hG i hi ν hν A).trans ?_
    exact isCuspidal_iff_standardCoinvariants _ _ _ _ _ A
  · intro hv
    constructor
    · intro J _ x ℓ
      exact isCompact_iUnion fun j => isCompact_coefficientSupportModCenter hG A hv (x j) (ℓ j)
    · intro hirr K
      exact (rationalPointsIrreducibleAdmissible F G hG A hirr).2 K

end Langlands.Aubert.General.RepresentedParabolic
