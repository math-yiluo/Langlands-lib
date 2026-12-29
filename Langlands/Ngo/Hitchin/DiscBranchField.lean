import Langlands.Ngo.Hitchin.DiscNormalPart

/-! # The integral closure attached to a normal integral finite flat cover of the disc -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped nonZeroDivisors

namespace Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {k : Type u} [Field k]
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k

private theorem branch_field (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra O A] [Module.Finite O A] [Module.Flat O A] :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (_ : Algebra O F) (_ : IsScalarTower O K F)
      (_ : FiniteDimensional K F), Nonempty (A ≃ₐ[O] integralClosure O F) := by
  let F := FractionRing A
  have hinj : Function.Injective (algebraMap O F) := by
    rw [IsScalarTower.algebraMap_eq O A F]
    exact (IsFractionRing.injective A F).comp (FaithfulSMul.algebraMap_injective O A)
  let : Algebra K F := (IsFractionRing.lift hinj : K →+* F).toAlgebra
  have : IsScalarTower O K F := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap hinj x).symm
  have : IsIntegralClosure A O F := by
    refine ⟨IsFractionRing.injective A F, fun {x} => ⟨fun hx => ?_, ?_⟩⟩
    · exact (isIntegrallyClosed_iff F).mp inferInstance hx.tower_top
    · rintro ⟨y, rfl⟩
      exact IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := O) y)
  have : Algebra.IsAlgebraic K F := isAlgebraic_of_isFractionRing O A K F
  have : IsLocalization (Algebra.algebraMapSubmonoid A O⁰) F :=
    IsIntegralClosure.isLocalization _ K _ _
  have : FiniteDimensional K F := .of_isLocalization O A O⁰
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨IsIntegralClosure.equiv O A F _⟩⟩

/-- An integral normal finite flat cover is the spectrum of the local integral closure
of the disc ring in a finite extension of its fraction field. -/
theorem branch_iso {W : Scheme.{u}} [IsIntegral W] [IsNormal W]
    (p : W ⟶ Spec (.of O)) [IsFinite p] [Flat p] :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (_ : Algebra O F) (_ : IsScalarTower O K F)
      (_ : FiniteDimensional K F),
      let A := integralClosure O F
      ∃ (_ : IsLocalRing A) (q : Spec (.of A) ⟶ W), IsIso q ∧ q ≫ p = Spec.algebraMap O A := by
  have : IsAffine W := isAffine_of_isAffineHom p
  have : Nonempty (⊤ : W.Opens) := ⟨⟨Classical.arbitrary W, trivial⟩⟩
  obtain ⟨hdom, hic⟩ := EtaleNormalLocallyIrreducible.isDomain_isIntegrallyClosed_sections
    (S := W) (fun x => ⟨IsNormal.stalk_isDomain x, IsNormal.stalk_normal x⟩) (isAffineOpen_top W)
  let f := Spec.preimage (W.isoSpec.inv ≫ p)
  let : Algebra O Γ(W, ⊤) := f.hom.toAlgebra
  have he : Spec.map f = W.isoSpec.inv ≫ p := Spec.map_preimage _
  have : Module.Finite O Γ(W, ⊤) := by
    apply RingHom.finite_algebraMap.mp
    change f.hom.Finite
    rw [← IsFinite.SpecMap_iff, he]
    infer_instance
  have : Module.Flat O Γ(W, ⊤) := by
    apply RingHom.flat_algebraMap_iff.mp
    change f.hom.Flat
    rw [← Flat.SpecMap_iff, he]
    infer_instance
  obtain ⟨F, _, _, _, _, _, ⟨e⟩⟩ := branch_field (k := k) Γ(W, ⊤)
  have : HenselianLocalRing O := by
    have : IsAdicComplete (IsLocalRing.maximalIdeal O) O := by
      rw [PowerSeries.maximalIdeal_eq_span_X]
      infer_instance
    constructor
    intro f hf x hx hu
    exact HenselianRing.is_henselian f hf x hx (hu.map _)
  let q := Spec.map e.toRingEquiv.toCommRingCatIso.hom
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Stacks.DiscreteValuationRing.Ramification.isLocalRing_integralClosure O F,
    q ≫ W.isoSpec.inv, ?_, ?_⟩
  · unfold q
    infer_instance
  · rw [Category.assoc, ← he]
    unfold q
    rw [← Spec.map_comp, Spec.algebraMap]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext e.commutes)

end Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
