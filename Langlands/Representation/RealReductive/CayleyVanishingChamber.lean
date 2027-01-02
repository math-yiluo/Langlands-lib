import Langlands.Representation.RealReductive.CayleyCartanChamber
import Langlands.Representation.RealReductive.CartanPositiveSystemExists
import Langlands.Representation.RealReductive.CartanRootTransport

/-! # Testing a Cartan normalizer on the roots vanishing on its fixed vectors -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.LinearLieGroup Filter
open scoped Classical Langlands.RealReductive Topology
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {g : G}
set_option maxHeartbeats 1500000

/-- Two vectors have the same strict real-part signs at the roots vanishing on `U`. -/
def SameVanishingChamber (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}
    (U : Set h) (X Y : h) : Prop :=
  ∀ α, R.IsCartanRoot h α → (∀ Z ∈ U, α Z = 0) → 0 < (α X).re * (α Y).re

/-- A functional on Cartan forms, killing all forms vanishing on the given set
and nonzero at each root not vanishing there. -/
theorem exists_vanishing_functional (hh : R.IsCartanSubalgebra h) (U : Set h) :
    ∃ y : Module.Dual ℝ (h →ₗ[ℝ] ℂ),
      (∀ α, (∀ Z ∈ U, α Z = 0) → y α = 0) ∧
        ∀ α, R.IsCartanRoot h α → y α = 0 → ∀ Z ∈ U, α Z = 0 := by
  let P : Subspace ℝ (Module.Dual ℝ (h →ₗ[ℝ] ℂ)) :=
    { carrier := {y | ∀ α : h →ₗ[ℝ] ℂ, (∀ Z ∈ U, α Z = 0) → y α = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun ha hb α hz => by rw [LinearMap.add_apply,ha α hz,hb α hz,add_zero]
      smul_mem' := fun c _ ha α hz => by rw [LinearMap.smul_apply,ha α hz,smul_zero] }
  let D := {α : h →ₗ[ℝ] ℂ | R.IsCartanRoot h α ∧ ¬ ∀ Z ∈ U, α Z = 0}
  have hd : D.Finite := (finite_cartanRoots hh).subset (fun _ h => h.1)
  let : Finite D := hd.to_subtype
  let f : D → Module.Dual ℝ P := fun α => (LinearMap.applyₗ (R := ℝ) α.val).comp P.subtype
  have he (α : D) : ∃ y, f α y ≠ 0 := by
    obtain ⟨Z,hZ,hn⟩ := not_forall.mp α.property.2 |>.imp fun _ h => not_imp.mp h
    let eval : (h →ₗ[ℝ] ℂ) →ₗ[ℝ] ℂ := LinearMap.applyₗ (R := ℝ) Z
    have hv (l : ℂ →ₗ[ℝ] ℝ) : l.comp eval ∈ P := by
      intro β hβ
      change l (β Z) = 0
      rw [hβ Z hZ,map_zero]
    by_cases hr : (α.val Z).re = 0
    · exact ⟨⟨_,hv Complex.imLm⟩,fun hi => hn (Complex.ext hr hi)⟩
    · exact ⟨⟨_,hv Complex.reLm⟩,hr⟩
  obtain ⟨y,hy⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (K := ℝ) (M := P) (ι := D) f he
  exact ⟨y,y.property,fun α ha hz => Classical.byContradiction fun h => hy ⟨α,ha,h⟩ hz⟩

/-- A normalizer fixing `U` acts trivially if it preserves the chamber of one
vector for the roots vanishing on `U`. -/
theorem adjoint_eq_of_sameVanishingChamber (hI : R.IsInnerType) (hh : R.IsCartanSubalgebra h)
    (hg : R.conjSubalgebra g h = h) {U : Set h} (hf : ∀ Z ∈ U, cartanAdjoint hg Z = Z)
    {X : h} (hs : R.SameVanishingChamber U X (cartanAdjoint hg X)) (Y : h) :
    R.adjoint g (Y : R.lieAlgebra) = Y := by
  obtain ⟨y,hz,hy⟩ := exists_vanishing_functional hh U
  let l : Module.Dual ℝ (h →ₗ[ℝ] ℂ) := Complex.reLm.comp (LinearMap.applyₗ (R := ℝ) X)
  let d := cartanAdjoint hg
  have he (α : h →ₗ[ℝ] ℂ) : y (α.comp d) = y α := by
    rw [← sub_eq_zero,← map_sub]
    apply hz
    intro Z hZ
    rw [LinearMap.sub_apply,LinearMap.comp_apply,hf Z hZ,sub_self]
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ α, R.IsCartanRoot h α →
      0 < (y + t • l) α * (y + t • l) (α.comp d) := by
    apply (finite_cartanRoots hh).eventually_all.mpr
    intro α ha
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,he]
    by_cases hα : y α = 0
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [hα,zero_add,zero_add,mul_mul_mul_comm]
      exact mul_pos (mul_pos ht ht) (hs α ha (hy α ha hα))
    · have hc : Continuous (fun t : ℝ =>
          (y α + t * l α) * (y α + t * l (α.comp d))) := by fun_prop
      exact (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
        (lt_mem_nhds (by simpa using mul_self_pos.mpr hα))
  obtain ⟨t,ht⟩ := ht.exists
  have hd : (R.cartanConjLieEquiv hg).toLinearEquiv.toLinearMap = d := by
    apply LinearMap.ext
    exact fun Z => Subtype.ext (R.coe_cartanConjLieEquiv hg Z)
  apply adjoint_eq_of_root_signs hI hh hg (y + t • l) _ Y
  rw [hd]
  exact ht

end Langlands.RealReductive.RealReductiveGroup
