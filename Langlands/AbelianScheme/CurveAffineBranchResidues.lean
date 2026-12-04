import Langlands.AbelianScheme.CurveNormalizationBranchResidues
import Langlands.AlgebraicGeometry.Modules.DerivedSections
import Langlands.AlgebraicGeometry.Picard.StalkTangent
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import WeilConjectures.AlgebraicGeometry.Morphisms.Finite.GeometricFiber

/-! # Evaluation on the geometric branches of an affine chart -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.AlgebraicGeometry.Modules.DerivedSections

noncomputable section

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k))
  (ν : Y ⟶ X) [IsAffineHom ν] {U : X.Opens} (hU : IsAffineOpen U)

/-- The algebra of sections on an open is the actual global-function algebra of the
open subscheme, transported along the section isomorphism. -/
abbrev openSectionAlgebra {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (U : X.Opens) :
    Algebra k Γ(X, U) :=
  ((structureRingHom (U.ι ≫ p)) ≫ U.topIso.hom).hom.toAlgebra

/-- On an affine open the scalar map on sections is the ring map corresponding to its
structure morphism over the field. -/
theorem openSectionRingHom_eq_specPreimage :
    structureRingHom (U.ι ≫ p) ≫ U.topIso.hom = Spec.preimage (hU.fromSpec ≫ p) := by
  apply (cancel_mono (Scheme.ΓSpecIso Γ(X, U)).inv).mp
  rw [Scheme.ΓSpecIso_inv_naturality (Spec.preimage (hU.fromSpec ≫ p)), Spec.map_preimage]
  change (structureRingHom (U.ι ≫ p) ≫ U.topIso.hom) ≫ (Scheme.ΓSpecIso Γ(X, U)).inv =
    structureRingHom ((hU.isoSpec.inv ≫ U.ι) ≫ p)
  rw [Category.assoc, ← hU.isoSpec_inv_appTop]
  simp only [structureRingHom, Scheme.Hom.comp_appTop, Category.assoc]

/-- Localization at the prime of a point in an affine chart identifies with the actual
stalk as an algebra over the base field. -/
def affineStalkAlgEquiv (x : X) (hx : x ∈ U) :
    letI := openSectionAlgebra p U
    letI := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver p x
    Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal ≃ₐ[k] X.presheaf.stalk x := by
  letI := openSectionAlgebra p U
  letI := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver p x
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  haveI := hU.isLocalization_stalk ⟨x, hx⟩
  have hr : Spec.preimage (X.fromSpecStalk x ≫ p) =
      (structureRingHom (U.ι ≫ p) ≫ U.topIso.hom) ≫ X.presheaf.germ U x hx := by
    rw [openSectionRingHom_eq_specPreimage p hU]
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, ← Category.assoc]
    change X.fromSpecStalk x ≫ p = hU.fromSpecStalk hx ≫ p
    rw [IsAffineOpen.fromSpecStalk_eq_fromSpecStalk]
  haveI : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom hr)
  exact (IsLocalization.algEquiv (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal) (X.presheaf.stalk x)).restrictScalars k

/-- The affine restriction of a morphism over `k` acts on sections by a `k`-algebra map. -/
def affineAppAlgHom :
    letI := openSectionAlgebra p U
    letI := openSectionAlgebra (ν ≫ p) (ν ⁻¹ᵁ U)
    Γ(X, U) →ₐ[k] Γ(Y, ν ⁻¹ᵁ U) := by
  letI := openSectionAlgebra p U
  letI := openSectionAlgebra (ν ≫ p) (ν ⁻¹ᵁ U)
  refine { (ν.app U).hom with commutes' := fun a ↦ ?_ }
  have h : (structureRingHom (U.ι ≫ p) ≫ U.topIso.hom) ≫ ν.app U =
      structureRingHom ((ν ⁻¹ᵁ U).ι ≫ ν ≫ p) ≫ (ν ⁻¹ᵁ U).topIso.hom := by
    rw [openSectionRingHom_eq_specPreimage p hU,
      openSectionRingHom_eq_specPreimage (ν ≫ p) (hU.preimage ν)]
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc,
      Scheme.Hom.SpecMap_app_fromSpec ν hU, Category.assoc]
  exact congrArg (fun f : CommRingCat.of k ⟶ Γ(Y, ν ⁻¹ᵁ U) ↦ f.hom a) h

variable {y : Spec (.of k) ⟶ X} (hy : y default ∈ U) (hycomp : y ≫ p = 𝟙 _)

include hycomp in
private theorem affinePoint_commutes (a : k) :
    letI := openSectionAlgebra p U
    Scheme.Hom.affinePoint y hU hy (algebraMap k Γ(X, U) a) = a := by
  letI := openSectionAlgebra p U
  let φ := CommRingCat.ofHom (Scheme.Hom.affinePoint y hU hy)
  have h : (structureRingHom (U.ι ≫ p) ≫ U.topIso.hom) ≫ φ = 𝟙 _ := by
    rw [openSectionRingHom_eq_specPreimage p hU]
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc,
      Scheme.Hom.SpecMap_affinePoint_fromSpec, Spec.map_id, hycomp]
  exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of k ↦ f.hom a) h

/-- Evaluation on the sections of an affine chart at a rational point. -/
def affineRationalEvaluation :
    letI := openSectionAlgebra p U
    Γ(X, U) →ₐ[k] k :=
  letI := openSectionAlgebra p U
  { Scheme.Hom.affinePoint y hU hy with commutes' := affinePoint_commutes p hU hy hycomp }

/-- The kernel of rational evaluation is the prime ideal of the underlying point. -/
theorem ker_affinePoint :
    RingHom.ker (Scheme.Hom.affinePoint y hU hy) = (hU.primeIdealOf ⟨y default, hy⟩).asIdeal := by
  have he : (⟨RingHom.ker (Scheme.Hom.affinePoint y hU hy), inferInstance⟩ : PrimeSpectrum Γ(X, U)) =
      hU.primeIdealOf ⟨y default, hy⟩ := by
    apply hU.fromSpec.isOpenEmbedding.injective
    rw [hU.fromSpec_primeIdealOf, ← Spec.map_default_eq, ← Scheme.Hom.comp_apply,
      Scheme.Hom.SpecMap_affinePoint_fromSpec]
  exact congrArg PrimeSpectrum.asIdeal he

/-- Evaluation of a function on the normalized affine chart at a branch over a
rational point of the original chart. -/
def affineBranchEvaluation (b : ν.GeometricFiber y) :
    letI := openSectionAlgebra (ν ≫ p) (ν ⁻¹ᵁ U)
    Γ(Y, ν ⁻¹ᵁ U) →ₐ[k] k := by
  letI := openSectionAlgebra p U
  letI := openSectionAlgebra (ν ≫ p) (ν ⁻¹ᵁ U)
  letI := Scheme.Hom.affineAlgebra ν (Y₀ := U)
  let t := ν.geometricFiberEquivPointsOver y hU hy b
  refine { t.val with commutes' := fun a ↦ ?_ }
  rw [← (affineAppAlgHom p ν hU).commutes]
  change t (algebraMap Γ(X, U) Γ(Y, ν ⁻¹ᵁ U) (algebraMap k Γ(X, U) a)) = a
  exact (RingHom.congr_fun t.property _).trans (affinePoint_commutes p hU hy hycomp a)

@[simp]
theorem affineBranchEvaluation_affineAppAlgHom (b : ν.GeometricFiber y) (a : Γ(X, U)) :
    letI := openSectionAlgebra p U
    letI := openSectionAlgebra (ν ≫ p) (ν ⁻¹ᵁ U)
    affineBranchEvaluation p ν hU hy hycomp b (affineAppAlgHom p ν hU a) =
      Scheme.Hom.affinePoint y hU hy a := by
  letI := Scheme.Hom.affineAlgebra ν (Y₀ := U)
  exact RingHom.congr_fun (ν.geometricFiberEquivPointsOver y hU hy b).property a

/-- Branch evaluation is onto the product of the rational residue fields. -/
theorem surjective_affineBranchEvaluations [IsFinite ν] :
    Function.Surjective (fun f b ↦ affineBranchEvaluation p ν hU hy hycomp b f) := by
  letI := openSectionAlgebra (ν ≫ p) (ν ⁻¹ᵁ U)
  apply surjective_pi_of_distinct_rational_evaluations
  intro a b hab
  apply (ν.geometricFiberEquivPointsOver y hU hy).injective
  apply Subtype.ext
  exact congrArg AlgHom.toRingHom hab

/-- At a rational point over an algebraically closed field, the geometric branches
are the prime ideals of the normalization chart above the rational point's kernel. -/
def affineBranchIdealEquiv [IsFinite ν] [IsAlgClosed k] :
    letI := Scheme.Hom.affineAlgebra ν (Y₀ := U)
    ν.GeometricFiber y ≃ (RingHom.ker (Scheme.Hom.affinePoint y hU hy)).primesOver Γ(Y, ν ⁻¹ᵁ U) := by
  letI := openSectionAlgebra (ν ≫ p) (ν ⁻¹ᵁ U)
  letI := Scheme.Hom.affineAlgebra ν (Y₀ := U)
  letI := Scheme.Hom.finite_affineAlgebra ν hU
  let e := ν.geometricFiberEquivPointsOver y hU hy
  refine Equiv.ofBijective (fun b ↦ ⟨RingHom.ker (e b).val,
    inferInstance, RingHom.PointsOver.ker_liesOver (e b)⟩) ⟨?_, ?_⟩
  · intro a b hab
    apply e.injective
    apply Subtype.ext
    have hker : RingHom.ker (e a).val = RingHom.ker (e b).val := congrArg Subtype.val hab
    exact congrArg AlgHom.toRingHom (rationalEvaluation_eq_of_ker_eq
      (f := affineBranchEvaluation p ν hU hy hycomp a)
      (g := affineBranchEvaluation p ν hU hy hycomp b) hker)
  · intro q
    obtain ⟨t, ht⟩ := RingHom.PointsOver.exists_ker_eq
      (φ := Scheme.Hom.affinePoint y hU hy) q.val
    exact ⟨e.symm t, Subtype.ext (by simpa only [e.apply_symm_apply] using ht)⟩

@[simp]
theorem affineBranchIdealEquiv_apply [IsFinite ν] [IsAlgClosed k]
    (b : ν.GeometricFiber y) :
    letI := openSectionAlgebra (ν ≫ p) (ν ⁻¹ᵁ U)
    (affineBranchIdealEquiv p ν hU hy hycomp b).val =
      RingHom.ker (affineBranchEvaluation p ν hU hy hycomp b).toRingHom :=
  rfl

/-- The affine normalization quotient has dimension at least the number of branches
minus one, with equality precisely when every function with equal branch residues
comes from the original affine chart. -/
theorem affineBranchResidue_codimension [IsFinite ν] [Surjective ν] [IsAlgClosed k]
    (hfin : letI := openSectionAlgebra p U
      letI := openSectionAlgebra (ν ≫ p) (ν ⁻¹ᵁ U)
      Module.Finite k (Γ(Y, ν ⁻¹ᵁ U) ⧸ (affineAppAlgHom p ν hU).toLinearMap.range)) :
    letI := openSectionAlgebra p U
    letI := openSectionAlgebra (ν ≫ p) (ν ⁻¹ᵁ U)
    let S := (affineAppAlgHom p ν hU).toLinearMap.range
    let d := Module.finrank k (Γ(Y, ν ⁻¹ᵁ U) ⧸ S)
    let r := Nat.card (ν.GeometricFiber y)
    r - 1 ≤ d ∧ (d = r - 1 ↔ ∀ f,
      (∀ a b, affineBranchEvaluation p ν hU hy hycomp a f =
        affineBranchEvaluation p ν hU hy hycomp b f) → f ∈ S) := by
  letI := openSectionAlgebra p U
  letI := openSectionAlgebra (ν ≫ p) (ν ⁻¹ᵁ U)
  letI := Fintype.ofFinite (ν.GeometricFiber y)
  letI := hfin
  obtain ⟨x, hx⟩ := ν.surjective (y default)
  obtain ⟨b, -⟩ := Scheme.Hom.GeometricFiber.exists_apply_default_eq ν y x hx
  let ρ := LinearMap.pi fun a ↦ (affineBranchEvaluation p ν hU hy hycomp a).toLinearMap
  rw [Nat.card_eq_fintype_card]
  exact finrank_quotient_ge_branch_count_sub_one b _ ρ
    (surjective_affineBranchEvaluations p ν hU hy hycomp)
    (by
      rintro _ ⟨f, rfl⟩ a b
      exact (affineBranchEvaluation_affineAppAlgHom p ν hU hy hycomp a f).trans
        (affineBranchEvaluation_affineAppAlgHom p ν hU hy hycomp b f).symm)

/-- On an affine chart around a rational point, the diagonal residue condition says
that every section with equal residues on all branches comes from the original chart. -/
def affineBranchDiagonal [IsAlgClosed k] [LocallyOfFiniteType p]
    (x : X) (hx : IsClosed ({x} : Set X))
    {W : X.Opens} (hW : IsAffineOpen W) (hxW : x ∈ W) : Prop :=
  let y := pointOfClosedPoint p x hx
  let hy : y default ∈ W := by simpa [y] using hxW
  let hycomp := pointOfClosedPoint_comp p x hx
  ∀ b : Γ(Y, ν ⁻¹ᵁ W),
    (∀ i j, affineBranchEvaluation p ν hW hy hycomp i b =
      affineBranchEvaluation p ν hW hy hycomp j b) → ∃ a : Γ(X, W), ν.app W a = b

end Langlands.AbelianScheme
