import Langlands.BaseChange.GeneralLinearActualModulus
import Langlands.BaseChange.Unitary.SimilitudeAdjointTwistProof
import Langlands.BaseChange.Unitary.UnitaryScalarCommutantIrreducible
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesGeometry
import Langlands.GroupScheme.Rational.AffineGeometricUnipotentRadical
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.Representation.Aubert.General.NormalizedInductionUnitarity
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.Representation.Aubert.General.RationalStandardInductionNonzero
import Langlands.Representation.Exponents.ArbitraryParabolicQuotientCompactProof
import Langlands.Representation.Exponents.LeviRadicalCompactSubgroups
import Langlands.Representation.Exponents.MaximalLeviReducibilityUnitaryProof
import Langlands.Representation.Induction.ClosedSemidirectDecomposition

/-! # Irreducibility of a unitary principal series with scalar commuting algebra -/

noncomputable section

universe u

open CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open _root_.AlgebraicGeometry (IsAffineHom IsAffine isAffine_of_isAffineHom Smooth)
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General
open Langlands.Aubert.General.RepresentedParabolic (pointImage)
open Langlands.GroupScheme
open Topology

namespace Langlands.BaseChange.Unitary.PrincipalSeries

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}

/-- The two factors of a closed triple are complements inside the product subgroup. -/
private theorem tripleDecomposition (T : ClosedSemidirect.Triple G) :
    IsSemidirectDecomposition T.P T.M T.U := by
  refine IsSemidirectDecomposition.of_isComplement'_symm T.M_le_P T.U_le_P ?_ ?_
  · intro p hp
    change p ∈ (T.P : Set G) at hp
    rw [T.product_eq] at hp
    obtain ⟨m, hm, v, hv, rfl⟩ := hp
    exact (Subgroup.normalizer (T.U : Set G)).mul_mem
      (T.normalizes hm) (Subgroup.le_normalizer hv)
  · apply (Subgroup.isComplement_iff_bijective (T.U.subgroupOf T.P) (T.M.subgroupOf T.P)).2
    let e := (Subgroup.subgroupOfEquivOfLe T.U_le_P).prodCongr
      (Subgroup.subgroupOfEquivOfLe T.M_le_P)
    exact T.combine_bijective.comp e.bijective

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- A unitary unramified principal series of a rational Borel model is irreducible
when its equivariant endomorphisms are scalar. -/
theorem unitaryScalarCommutantIrreducible (M : RationalBorelModel k B) :
    UnitaryScalarCommutantIrreducible M := by
  classical
  intro χ hχ hscalar
  let T := B.borel
  let : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  let : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let : Smooth M.group.X.hom := M.reductive.smooth
  let : TopologicalSpace (rationalPoints M.group) := rationalPointTopology k M.group.X
  let : T2Space k := BruhatTits.localField_t2Space k
  let : IsTopologicalGroup (rationalPoints M.group) := rationalPoint_isTopologicalGroup k M.group
  let : T2Space (rationalPoints M.group) := rationalPoint_t2Space k M.group
  let : LocallyCompactSpace (rationalPoints M.group) := rationalPoint_locallyCompactSpace k M.group
  let : NonarchimedeanGroup (rationalPoints M.group) := by
    constructor
    intro V hV
    obtain ⟨K, _, hK⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
      (rationalPoints M.group)).mp (BruhatTits.rationalPoint_isLocallyProfinite k M.group)).2 V hV
    exact ⟨K, hK⟩
  let e : rationalPoints M.group ≃ₜ* G :=
    { toMulEquiv := M.points
      continuous_toFun := M.topology.continuous
      continuous_invFun := (M.points.toEquiv.isHomeomorph_iff.mp M.topology).2 }
  let : T2Space G := e.symm.toHomeomorph.isEmbedding.t2Space
  let : SecondCountableTopology (rationalPoints M.group) :=
    RationalPointFamily.reductiveRationalPoint_secondCountable k M.group M.reductive
  let : SecondCountableTopology G := e.symm.toHomeomorph.secondCountableTopology
  let : NonarchimedeanGroup G :=
    NonarchimedeanGroup.nonarchimedean_of_emb e.toMonoidHom e.toHomeomorph.isOpenEmbedding
  have hB := M.isBorelPair.1.isParabolicSubgroup
  let : CompactSpace (Induction.LeftQuotient (pointImage M.borelMap)) :=
    RepresentedParabolic.arbitraryParabolicQuotientCompact k M.group M.reductive
      M.borel M.borelMap hB
  let : CompactSpace (Induction.LeftQuotient T.P) :=
    (Homeomorph.Quotient.congr e.toHomeomorph (fun x y => by
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change y * x⁻¹ ∈ pointImage M.borelMap ↔ e y * (e x)⁻¹ ∈ B.borel.P
      rw [← map_inv e, ← map_mul e, ← M.borel_eq]
      exact (Subgroup.mem_map_iff_mem (f := M.points.toMonoidHom)
        M.points.injective).symm)).compactSpace
  have hG : ∀ g : G, Measure.modularCharacter g = 1 := by
    intro g
    simpa only [e.apply_symm_apply] using
      (modularCharacter_continuousMulEquiv e (e.symm g)).trans
        (RationalPointFamily.rationalReductiveUnimodularity k M.group M.reductive
          standardCocharacter (e.symm g))
  have hU (x : rationalPoints M.group) :
      x ∈ pointImage (M.radicalMap ≫ M.borelMap) ↔ e x ∈ T.U := by
    change x ∈ pointImage (M.radicalMap ≫ M.borelMap) ↔ e x ∈ B.borel.U
    rw [← M.radical_eq]
    exact (Subgroup.mem_map_iff_mem (f := M.points.toMonoidHom) M.points.injective).symm
  let eU := subgroupEquivOfMem e (pointImage (M.radicalMap ≫ M.borelMap)) T.U hU
  have hUc : Jacquet.Localization.IsLimitOfCompactSubgroups T.U := by
    intro C hC
    obtain ⟨K, hK, hCK⟩ := RepresentedParabolic.isLimitOfCompactSubgroups_pointImage_radical
      M.borelMap M.radicalMap hB.isClosedSubgroup M.isRadical.1 (eU.symm '' C)
      (hC.image eU.symm.continuous)
    refine ⟨K.map eU.toMonoidHom, hK.image eU.continuous, ?_⟩
    intro x hx
    exact ⟨eU.symm x, hCK ⟨x, hx, rfl⟩, eU.apply_symm_apply x⟩
  have hδU := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U hUc
  let : LocallyCompactSpace T.M := T.closed_M.locallyCompactSpace
  let : LocallyCompactSpace T.U := T.closed_U.locallyCompactSpace
  let : LocallyCompactSpace T.P := T.closed_P.locallyCompactSpace
  borelize (↥T.M)
  have hM (m : T.M) : Measure.modularCharacter m = 1 := by
    rw [modularCharacter_eq_innerConjugation]
    have he : innerConjugation m = ContinuousMulEquiv.refl T.M := by
      apply DFunLike.ext
      intro n
      change m * n * m⁻¹ = n
      have hcomm : m * n = n * m := by
        obtain ⟨x, rfl⟩ := M.torusPoints_surjective m
        obtain ⟨y, rfl⟩ := M.torusPoints_surjective n
        rw [← map_mul, ← map_mul, mul_comm x y]
      rw [hcomm, mul_inv_cancel_right]
    rw [he, mulEquivHaarChar_refl]
  let d := tripleDecomposition T
  have hd : Continuous d.projection := by
    rw [T.isSemidirectDecomposition_projection d]
    exact KazhdanPatterson.continuous_triple_projection T
  have hδ (p : T.P) : Measure.modularCharacter p =
      (HaarModulus.closedRestrictCharacter T.U T.closed_U T.P d.le_normalizer p : ℝ≥0) := by
    simpa only [HaarModulus.closedRestrictCharacter_eq] using
      d.modularCharacter_eq_restrictCharacter_of_unimodular hd hM
        (by simpa only [IsUnimodularModulus, HaarModulus.closedNormalizerCharacter_eq]
          using hδU) p
  let A := χ.smoothCharacter.toSmoothRep
  have hA : A.IsAdmissible := by
    have : Module.Finite ℂ A := inferInstanceAs (Module.Finite ℂ ℂ)
    exact ⟨A.isSmooth, fun _ => inferInstance⟩
  have hAu : IsUnitarizable A.representation := by
    let c : InnerProductSpace.Core ℂ ℂ := InnerProductSpace.toCore
    refine ⟨{ toInnerProductCore := c, invariant := ?_ }⟩
    intro m
    change ∀ v w : ℂ,
      inner ℂ ((χ.toMonoidHom m : ℂ) • v) ((χ.toMonoidHom m : ℂ) • w) = inner ℂ v w
    intro v w
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hχ m,
      Complex.ofReal_one, one_pow, one_mul]
  have : Nontrivial A := inferInstanceAs (Nontrivial ℂ)
  let E := SmoothRep.equivOfIso (B.trivialRadical.normalizedInductionIso d rfl hδU A)
  have := nontrivial_normalizedInduction d T.closed_U hd A
  have : Nontrivial (B.principalSeries χ) := E.toLinearEquiv.symm.injective.nontrivial
  have hadm : (B.principalSeries χ).IsAdmissible :=
    isAdmissible_of_injective E.toIntertwiningMap E.toLinearEquiv.injective
      (normalizedInductionFunctor_obj_isAdmissible d T.closed_U hd A hA)
  borelize G
  have hunit : IsUnitarizable (B.principalSeries χ).representation :=
    (isUnitarizable_iff_of_equiv E).mpr
      (normalizedInductionFunctor_obj_isUnitarizable_of_compactSpace d T.closed_U
        T.closed_P hG hδ A hAu)
  have hsem := admissibleUnitarySemisimplicity G (compactOpenCofinal_of_nonarchimedean G)
    (B.principalSeries χ) (B.principalSeries χ).representation hadm hunit
  by_contra hirr
  obtain ⟨f, hf⟩ := RepresentedParabolic.exists_nonscalar_endomorphism_of_semisimple
    (B.principalSeries χ) hsem hirr
  obtain ⟨z, hz⟩ := hscalar (SmoothRep.hom f)
  exact hf ⟨z, fun v => congrArg (fun F : Endomorphism χ => F v) hz⟩

end Langlands.BaseChange.Unitary.PrincipalSeries
