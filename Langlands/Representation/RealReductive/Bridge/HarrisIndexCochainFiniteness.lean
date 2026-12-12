import Langlands.Representation.Archimedean.AdmissibleTensorCovariants
import Langlands.Representation.Archimedean.DolbeaultCasimirHomotopy
import Langlands.Representation.Archimedean.RelativeCohomologyFiniteness

/-! # Finiteness of the cochains in the index trace formula -/

noncomputable section

open Langlands.Algebra Langlands.Archimedean
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w b

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {X : Type w} [AddCommGroup X] [Module ℂ X]
  {P : HarishChandraPair K L}

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Dolbeault cochains for an admissible Harish-Chandra module and a
finite-dimensional continuous compact type are finite-dimensional. -/
theorem finiteDimensional_dolbeaultCochains
    {ρ : Representation ℂ K X} {π : L →ₗ⁅ℂ⁆ Module.End ℂ X}
    (hρ : IsAdmissibleGKModule ρ)
    (had : ∀ (x : L) (l : Module.Dual ℂ L), Continuous fun k => l (P.ad k x))
    (H : HermitianGrading P)
    {E : Type b} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {σK : Representation ℂ K E}
    {σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E}
    (hσ : ∀ (x : E) (l : Module.Dual ℂ E), Continuous fun k => l (σK k x)) (q : ℕ) :
    FiniteDimensional ℂ ↥(H.dolbeaultCochains ρ π σK σ q) := by
  let T := X ⊗[ℂ] Module.Dual ℂ E
  let η := ρ.tprod σK.dual
  let C := H.dolbeaultCochains ρ π σK σ q
  let D := P.equivariantCochains η q
  let e : T ≃ₗ[ℂ] (E →ₗ[ℂ] X) :=
    TensorProduct.comm ℂ X (Module.Dual ℂ E) ≪≫ₗ dualTensorHomEquiv ℂ E X
  have htmul (x : X) (l : Module.Dual ℂ E) (y : E) :
      e (x ⊗ₜ[ℂ] l) y = l y • x := rfl
  have hAction (k : K) (t : T) (y : E) :
      e (η k t) (σK k y) = ρ k (e t y) := by
    refine TensorProduct.inductionOn (motive := fun t => e (η k t) (σK k y) = ρ k (e t y))
      (t : X ⊗[ℂ] Module.Dual ℂ E) ?_ ?_
    · intro x l
      have hInv : σK k⁻¹ (σK k y) = y := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      simp only [η, Representation.tprod_apply, TensorProduct.map_tmul, htmul, map_smul,
        Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, hInv]
    · intro z t hz ht
      simp only [map_add, LinearMap.add_apply, hz, ht]
  let lift (c : C) : L [⋀^Fin q]→ₗ[ℂ] T :=
    e.symm.toLinearMap.compAlternatingMap (c.val.compLinearMap H.minusProj)
  have hLift (c : C) : lift c ∈ D := by
    intro k Y
    apply e.injective
    apply LinearMap.ext
    have hY : (fun i => H.minusProj (P.ad k (Y i))) =
        fun i => H.minusAd k (H.minusProj (Y i)) :=
      funext fun i => H.minusProj_ad k Y i
    have heq (y : E) :
        e (lift c (fun i => P.ad k (Y i))) (σK k y) =
          e (η k (lift c Y)) (σK k y) := by
      rw [hAction]
      change e (e.symm (c.val (fun i => H.minusProj (P.ad k (Y i))))) (σK k y) =
        ρ k (e (e.symm (c.val (fun i => H.minusProj (Y i)))) y)
      rw [e.apply_symm_apply, e.apply_symm_apply, hY]
      exact c.property.2 k (fun i => H.minusProj (Y i)) y
    intro y
    have hy : σK k (σK k⁻¹ y) = y := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    simpa only [hy] using heq (σK k⁻¹ y)
  let f : ↥C →ₗ[ℂ] ↥D :=
    { toFun := fun c => ⟨lift c, hLift c⟩
      map_add' := fun c d => Subtype.ext (AlternatingMap.ext fun _ => map_add e.symm _ _)
      map_smul' := fun a c => Subtype.ext (AlternatingMap.ext fun _ => map_smul e.symm a _) }
  have hf : Function.Injective f := by
    intro c d h
    apply Subtype.ext
    apply AlternatingMap.ext
    intro Y
    have hY : (fun i => H.minusProj ((Y i : H.minus) : L)) = Y :=
      funext fun i => Subtype.ext (H.projMinus_of_mem_minus (Y i).property)
    have heq := congrArg (fun c : D => c.val (fun i => (Y i : L))) h
    change e.symm (c.val (fun i => H.minusProj (Y i))) =
      e.symm (d.val (fun i => H.minusProj (Y i))) at heq
    exact e.symm.injective (by simpa only [hY] using heq)
  let : FiniteDimensional ℂ ↥D :=
    P.finiteDimensional_equivariantTensorCochains ρ σK.dual hρ had
      (continuous_dual_coefficients σK hσ) q
  exact FiniteDimensional.of_injective (V := ↥C) (V₂ := ↥D) f hf

end Langlands.RealReductive
