import Langlands.Stabilization.Ordinary.Local.RowGermCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Duality and evaluation for coefficients of a family of rows -/

open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false
universe u v w z

namespace Langlands.Stabilization.Ordinary.Local

section Coordinates

variable {A : Tests.{u,v}} {L : Submodule ℂ (Dist A)} {J : Type w} [Fintype J]
    (b : Module.Basis J ℂ L)

private theorem interpolate_rows :
    ∃ t : (J → ℂ) →ₗ[ℂ] A.Test, ∀ c : J → ℂ, ∀ j, (b j).val (A.classOf (t c)) = c j := by
  let p : A.Test →ₗ[ℂ] J → ℂ := LinearMap.pi fun j => (b j).val.comp A.classOf
  have : FiniteDimensional ℂ L := Module.Finite.of_basis b
  have h : Function.Surjective L.subtype.flip :=
    LinearMap.flip_surjective_iff₁.mpr L.injective_subtype
  have hp : Function.Surjective p := by
    intro c
    obtain ⟨f, hf⟩ := h (b.constr ℂ c)
    obtain ⟨x, rfl⟩ := A.kernel.mkQ_surjective f
    refine ⟨x, funext fun j => ?_⟩
    exact (LinearMap.congr_fun hf (b j)).trans (b.constr_basis ℂ c j)
  obtain ⟨t, ht⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  exact ⟨t, fun c j => congrFun (LinearMap.congr_fun ht c) j⟩

private theorem expand_rows {x : Dist A} (hx : x ∈ L) (f : A.Q) :
    x f = ∑ j, rowGermCoord b x j * (b j).val f := by
  have h := congrArg (L.subtype.flip f) (b.sum_repr ⟨x, hx⟩)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  simp only [rowGermCoord, dite_eq_left hx]
  exact h.symm

private theorem change_rows {U : Submodule ℂ (Dist A)} (h : L ≤ U)
    {K : Type z} (a : Module.Basis K ℂ U) {x : Dist A} (hx : x ∈ L) (k : K) :
    rowGermCoord a x k = ∑ j, rowGermCoord b x j * rowGermCoord a (b j).val k := by
  let e := (a.coord k).comp (Submodule.inclusion h)
  have hv := congrArg e (b.sum_repr ⟨x, hx⟩)
  rw [map_sum] at hv
  simp only [map_smul, smul_eq_mul] at hv
  have hm (j) := h (b j).property
  simp only [rowGermCoord, dite_eq_left hx, dite_eq_left (h hx), dite_eq_left (hm _)]
  exact hv.symm

end Coordinates

theorem rowGermCoordinates : RowGermCoordinatesStatement.{u,v,w,z} := by
  intro A P L r g he hd
  have hm := (hd L).mp le_rfl
  constructor
  case right =>
    intro U h J _ b K a
    filter_upwards [hm] with i hi
    exact change_rows b h a hi
  intro J _ b k
  obtain ⟨t, ht⟩ := interpolate_rows b
  have expand (f : A.Q) (c : J → ℂ) (hf : ∀ j, (b j).val f = c j) :
      ∀ᶠ i in P, r i f = ∑ j, k i j * c j := by
    filter_upwards [he f, hm] with i hi hiL
    rw [← hi, expand_rows b hiL]
    exact Finset.sum_congr rfl fun j _ => congrArg (k i j * ·) (hf j)
  have test (c : J → ℂ) := expand _ c (ht c)
  have recover (c : J → ℂ) (f : A.Q) (hf : ∀ᶠ i in P, r i f = ∑ j, k i j * c j) :
      ∀ j, (b j).val f = c j := by
    let d := f - A.classOf (t c)
    have hker : L ≤ LinearMap.ker (Module.Dual.eval ℂ A.Q d) := by
      apply (hd _).mpr
      filter_upwards [hf, test c, he d] with i hi hi' hdi
      change g (r i) d = 0
      rw [hdi, show d = f - A.classOf (t c) from rfl, map_sub, hi, hi', sub_self]
    intro j
    have h := hker (b j).property
    change (b j).val (f - A.classOf (t c)) = 0 at h
    rw [map_sub, ht] at h
    exact sub_eq_zero.mp h
  refine ⟨⟨t, fun c => ⟨ht c, test c⟩⟩, fun c f => ⟨recover c f, expand f c⟩, ?_⟩
  intro c d
  constructor
  · intro h
    have eq := recover d (A.classOf (t c)) (by
      filter_upwards [test c, h] with i hi hi'
      exact hi.trans hi')
    exact funext fun j => (ht c j).symm.trans (eq j)
  · rintro rfl
    exact Eventually.of_forall fun _ => rfl

end Langlands.Stabilization.Ordinary.Local
