import Langlands.CommutativeAlgebra.StrictHenselianDvrExtension

/-! # Strictly Henselian DVR extensions with separable fraction fields -/

noncomputable section

universe u

open IsLocalRing

namespace Langlands.CommutativeAlgebra

/-- A domain DVR has a faithfully flat strictly Henselian DVR extension in the same
universe whose fraction field is separable over the original fraction field. -/
def SeparableStrictHenselianDvrExtensionStatement : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R],
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : IsDiscreteValuationRing S)
      (_ : HenselianLocalRing S) (_ : IsSepClosed (ResidueField S)) (_ : Algebra R S)
      (_ : Module.FaithfullyFlat R S),
      let : Algebra (FractionRing R) (FractionRing S) := FractionRing.liftAlgebra R _
      Algebra.IsSeparable (FractionRing R) (FractionRing S)

/-- Choose the maximal fixed-uniformizer subalgebra inside the separable closure. -/
theorem separableStrictHenselianDvrExtension : SeparableStrictHenselianDvrExtensionStatement.{u} := by
  intro R _ _ _
  let K := FractionRing R
  let Ω := SeparableClosure K
  have hinj : Function.Injective (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R K Ω]
    exact (algebraMap K Ω).injective.comp (IsFractionRing.injective R K)
  have : FaithfulSMul R Ω := (faithfulSMul_iff_algebraMap_injective R Ω).mpr hinj
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨S, hS⟩ := FixedUniformizer.exists_maximal (Ω := Ω) ht
  have : IsDiscreteValuationRing S := FixedUniformizer.isDiscreteValuationRing ht.ne_zero hS.1
  have : HenselianLocalRing S := FixedUniformizer.henselianLocalRing hS
  have : IsSepClosed (ResidueField S) := FixedUniformizer.isSepClosed_residueField hS
  have : IsLocalHom (algebraMap R S) := FixedUniformizer.isLocalHom ht hS.1
  have : Module.FaithfullyFlat R S := .of_flat_of_isLocalHom
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_⟩
  let L := FractionRing S
  let : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  let f : L →ₐ[R] Ω := IsFractionRing.liftAlgHom (g := S.val) Subtype.val_injective
  have hf : f.toRingHom.comp (algebraMap K L) = algebraMap K Ω := by
    apply IsFractionRing.ringHom_ext (A := R)
    intro r
    simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, AlgHom.commutes]
  let e : L →ₐ[K] Ω :=
    ⟨f.toRingHom, fun k ↦ RingHom.congr_fun hf k⟩
  exact Algebra.IsSeparable.of_algHom K Ω e

end Langlands.CommutativeAlgebra
