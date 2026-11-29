import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsSepClosed

/-!
# Extending a map of fields to separable closures, and restricting Galois groups along it
-/

noncomputable section

open IntermediateField
open scoped Topology

namespace Langlands.FieldTheory

variable {K K₁ Ω Ω₁ : Type*} [Field K] [Field K₁] [Field Ω] [Field Ω₁] [Algebra K Ω]
  [Algebra K₁ Ω₁] [IsSepClosure K Ω] [IsSepClosure K₁ Ω₁] (j : K →+* K₁)

/-- An extension `Ω → Ω₁` of a map of fields `j : K → K₁` to separable closures
(`IsSepClosed.lift`). -/
def sepClosureMap : Ω →+* Ω₁ :=
  letI : Algebra K Ω₁ := ((algebraMap K₁ Ω₁).comp j).toAlgebra
  haveI : IsSepClosed Ω₁ := IsSepClosure.sep_closed K₁
  haveI : Algebra.IsSeparable K Ω := IsSepClosure.separable
  (IsSepClosed.lift : Ω →ₐ[K] Ω₁).toRingHom

/-- `sepClosureMap j` extends `j`. -/
theorem sepClosureMap_algebraMap (a : K) :
    sepClosureMap j (algebraMap K Ω a) = algebraMap K₁ Ω₁ (j a) := by
  let _ : Algebra K Ω₁ := ((algebraMap K₁ Ω₁).comp j).toAlgebra
  have _ : IsSepClosed Ω₁ := IsSepClosure.sep_closed K₁
  have _ : Algebra.IsSeparable K Ω := IsSepClosure.separable
  exact (IsSepClosed.lift : Ω →ₐ[K] Ω₁).commutes a

/-- The restriction `Gal(Ω₁/K₁) → Gal(Ω/K)` along `sepClosureMap j`: an automorphism of `Ω₁`
over `K₁` is an automorphism over `K` and preserves the image of the normal extension `Ω/K`. -/
def sepClosureRes : Gal(Ω₁/K₁) →* Gal(Ω/K) :=
  letI : Algebra K K₁ := j.toAlgebra
  letI : Algebra K Ω₁ := ((algebraMap K₁ Ω₁).comp j).toAlgebra
  haveI : IsScalarTower K K₁ Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra Ω Ω₁ := (sepClosureMap j).toAlgebra
  haveI : IsScalarTower K Ω Ω₁ :=
    IsScalarTower.of_algebraMap_eq fun a => (sepClosureMap_algebraMap j a).symm
  (AlgEquiv.restrictNormalHom Ω).comp (AlgEquiv.restrictScalarsHom K)

/-- `sepClosureMap j` intertwines `sepClosureRes j τ` with `τ`. -/
theorem sepClosureMap_sepClosureRes (τ : Gal(Ω₁/K₁)) (a : Ω) :
    sepClosureMap j (sepClosureRes j τ a) = τ (sepClosureMap j a) := by
  let _ : Algebra K K₁ := j.toAlgebra
  let _ : Algebra K Ω₁ := ((algebraMap K₁ Ω₁).comp j).toAlgebra
  have _ : IsScalarTower K K₁ Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra Ω Ω₁ := (sepClosureMap j).toAlgebra
  have _ : IsScalarTower K Ω Ω₁ :=
    IsScalarTower.of_algebraMap_eq fun a => (sepClosureMap_algebraMap j a).symm
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) Ω a

/-- The restriction along `sepClosureMap j` is continuous for the Krull topologies: the fixing
group of a finite subextension `E = K(s)` of `Ω/K` contains the image of the fixing group of the
finite extension `K₁(ι(s))` of `K₁`. -/
theorem continuous_sepClosureRes : Continuous (sepClosureRes (Ω := Ω) (Ω₁ := Ω₁) j) := by
  classical
  apply continuous_of_continuousAt_one (sepClosureRes j)
  change Filter.Tendsto _ (𝓝 1) (𝓝 (sepClosureRes j 1))
  rw [map_one]
  apply Filter.tendsto_def.mpr
  intro U hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff K Ω U).mp hU
  let := hE
  obtain ⟨s, hs⟩ := (essFiniteType_iff (K := E)).mp inferInstance
  have _ : Algebra.IsSeparable K₁ Ω₁ := IsSepClosure.separable
  let M := adjoin K₁ (↑(s.image (sepClosureMap (Ω := Ω) (Ω₁ := Ω₁) j)) : Set Ω₁)
  have hM : FiniteDimensional K₁ M :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  apply (krullTopology_mem_nhds_one_iff K₁ Ω₁ _).mpr
  refine ⟨M, hM, fun σ hσ => hEU ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff, ← hs]
  intro y hy
  refine (forall_mem_adjoin_smul_eq_self_iff K
    (sepClosureRes (Ω := Ω) (Ω₁ := Ω₁) j σ)).mpr (fun x hx => ?_) y hy
  apply (sepClosureMap (Ω := Ω) (Ω₁ := Ω₁) j).injective
  exact (sepClosureMap_sepClosureRes j σ x).trans
    ((IntermediateField.mem_fixingSubgroup_iff M σ).mp hσ _
      (subset_adjoin K₁ _ (Finset.mem_image_of_mem _ hx)))

end Langlands.FieldTheory
