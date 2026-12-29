import Langlands.Stabilization.Local.WeightedReal.UnitaryContinuation
import Langlands.Stabilization.Local.WeightedReal.AxisRemovableProof
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Unitary extension and adjacent identities by common translation -/

noncomputable section

open Set Langlands.GMFamily Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
open Langlands.TraceFormula.Ordinary.WeightedCharacter.TraceChambers

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

namespace UnitaryContinuation

variable {X : Type*} [NormedAddCommGroup X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem unitary [FiniteDimensional ℂ H] (M : X → H ≃ₗᵢ[ℂ] K) (F : X → H →L[ℂ] K)
    {U : Set X} (hd : Dense U) (hF : Continuous F)
    (he : ∀ x ∈ U, F x = (M x).toLinearIsometry.toContinuousLinearMap) :
    ∃ N : X → H ≃ₗᵢ[ℂ] K, EqOn N M U ∧
      (fun x => (N x).toLinearIsometry.toContinuousLinearMap) = F := by
  have hi (z : H) : (fun x => ‖F x z‖) = (fun _ => ‖z‖) := by
    apply Continuous.ext_on hd (hF.clm_apply continuous_const).norm continuous_const
    intro x hx
    change ‖F x z‖ = ‖z‖
    rw [he x hx]
    exact (M x).norm_map z
  let := FiniteDimensional.of_surjective (M 0).toLinearEquiv.toLinearMap (M 0).surjective
  let T (x : X) : H →ₗᵢ[ℂ] K := ⟨(F x).toLinearMap, fun z => congrFun (hi z) x⟩
  have hsurj (x : X) : Function.Surjective (T x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (T x).toLinearMap) (M x).toLinearEquiv.finrank_eq).mp (T x).injective
  refine ⟨fun x => LinearIsometryEquiv.ofSurjective (T x) (hsurj x), ?_, rfl⟩
  intro x hx
  apply LinearIsometryEquiv.ext
  intro z
  exact DFunLike.congr_fun (he x hx) z

private theorem transition_continuous {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    [FiniteDimensional ℂ H] (A : X → H ≃ₗᵢ[ℂ] J) (B : X → H ≃ₗᵢ[ℂ] K)
    (ha : Continuous fun x => (A x).toLinearIsometry.toContinuousLinearMap)
    (hb : Continuous fun x => (B x).toLinearIsometry.toContinuousLinearMap) (u : J) :
    Continuous (fun x => B x ((A x).symm u)) := by
  let := FiniteDimensional.complete ℂ H
  let := FiniteDimensional.of_surjective (A 0).toLinearEquiv.toLinearMap (A 0).surjective
  let := FiniteDimensional.complete ℂ J
  have he : (fun x => (A x).symm.toLinearIsometry.toContinuousLinearMap) =
      (fun x => ((A x).toLinearIsometry.toContinuousLinearMap).adjoint) :=
    funext fun x => (A x).adjoint_eq_symm.symm
  have h : Continuous fun x => (A x).symm.toLinearIsometry.toContinuousLinearMap := by
    rw [he]
    exact ContinuousLinearMap.adjoint.continuous.comp ha
  exact hb.clm_apply (h.clm_apply continuous_const)

private theorem translate {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U : Set X}
    (ho : IsOpen U) (hd : Dense U) {x y : X} {f : X → Y} (hf : Continuous f)
    (he : ∀ t, x + t ∈ U → y + t ∈ U → f (x + t) = f (y + t)) : f x = f y := by
  have hd' (a : X) : Dense ((fun t => a + t) ⁻¹' U) := hd.preimage (Homeomorph.addLeft a).isOpenMap
  have ho' : IsOpen ((fun t => x + t) ⁻¹' U) := ho.preimage (Homeomorph.addLeft x).continuous
  have h : (fun t => f (x + t)) = (fun t => f (y + t)) :=
    Continuous.ext_on ((hd' x).inter_of_isOpen_left (hd' y) ho')
      (hf.comp (Homeomorph.addLeft x).continuous) (hf.comp (Homeomorph.addLeft y).continuous)
      fun t ht => he t ht.1 ht.2
  simpa using congrFun h 0

end UnitaryContinuation

open UnitaryContinuation in
/-- The unitary extensions satisfy the adjacent identities even on exceptional fibers. -/
theorem unitaryContinuation : UnitaryContinuationStatement.{u,v,w,z} := by
  intro E _ _ _ R a n e ι l hr hn D ho hd hi H _ _ _ K _ _ F M j U hf hm
  classical
  have hU : Dense U := hi.preimage e.toHomeomorph.isOpenMap
  have hUo : IsOpen U := by
    have hc : Continuous (realSlice (0 : Fin n → ℂ)) := by unfold realSlice; fun_prop
    exact ho.preimage (hc.comp e.continuous)
  let G := fun S => axisExtension (F S) D ∘ j
  have hu (S : Finset E) (hS : S ∈ parabolics R a) :
      ∃ N : StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S, EqOn N (M S) U ∧
        (fun x => (N x).toLinearIsometry.toContinuousLinearMap) = G S ∧
        AnalyticOnNhd ℝ (G S) univ := by
    let := FiniteDimensional.of_surjective (M S 0).toLinearEquiv.toLinearMap (M S 0).surjective
    obtain ⟨hh,hp,he⟩ := hf S hS
    have hb (x : Fin n → ℝ) (hx : realSlice 0 x ∈ D) : ‖F S (realSlice 0 x)‖ ≤ 1 := by
      obtain ⟨y, rfl⟩ := e.surjective x
      change ‖F S (j y)‖ ≤ 1
      rw [he y hx]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z
      rw [one_mul]
      exact (M S y).norm_map z |>.le
    obtain ⟨hD, _, _, ha, _⟩ := axisRemovable l hr hn (F S) D ho hd hi hh hp 1 hb
    have han : AnalyticOnNhd ℝ (G S) univ := fun x _ =>
      (ha (e x) (mem_univ _)).comp
        (ContinuousLinearEquiv.analyticAt (𝕜 := ℝ) (E := StrongDual ℝ a) (F := Fin n → ℝ) e x)
    obtain ⟨N, heq, hN⟩ := unitary (M S) (G S) hU han.continuous
      (fun x hx => (hD hx).trans (he x hx))
    exact ⟨N, heq, hN, han⟩
  let : ∀ S, Nonempty (StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S) := fun S => ⟨M S⟩
  choose! N hN using hu
  refine ⟨N, ?_, ?_⟩
  · have hc (S : Finset E) (hS : S ∈ parabolics R a) :
        Continuous (fun x => (N S x).toLinearIsometry.toContinuousLinearMap) := by
      rw [(hN S hS).2.1]
      exact (hN S hS).2.2.continuous
    intro S hS T hT v hv x y hxy
    apply LinearIsometryEquiv.ext
    intro u
    apply translate hUo hU (x := x) (y := y)
      (transition_continuous (N T) (N S) (hc T hT) (hc S hS) u)
    intro t hx hy
    have h := hm S hS T hT v hv (x + t) hx (y + t) hy (by simp [hxy])
    rw [(hN S hS).1 hx, (hN T hT).1 hx, (hN S hS).1 hy, (hN T hT).1 hy]
    exact DFunLike.congr_fun h u
  · intro S hS
    obtain ⟨he, hN', ha⟩ := hN S hS
    refine ⟨he, congrFun hN', ?_⟩
    intro z x _
    rw [← hN'] at ha
    let ev := (ContinuousLinearMap.apply ℂ (K S) z).restrictScalars ℝ
    exact (ev.analyticAt _).comp (ha x (mem_univ _))

end Langlands.Stabilization.Local.WeightedReal
