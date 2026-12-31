import Langlands.Endoscopy.Weighted.FacetIwahoriHecke

/-! # Coordinates in Bernstein's module from evaluations at Weyl representatives -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard
open scoped Pointwise

namespace Bernstein

section Evaluation

variable {A H G W : Type*} [CommRing A] [Ring H] [Algebra A H] [Group G]
  {I : Submodule H H} {T : W → H} {Ψ : H →ₗ[A] (G → A)} {σ : W → G}

omit [Group G] in
open Classical in
/-- A family of representatives with Kronecker delta evaluations reads off any
finite linear combination of the corresponding vectors. -/
theorem evaluate_sum [DecidableEq W] (hδ : ∀ i j, Ψ (T i) (σ j) = if i = j then 1 else 0)
    (c : W →₀ A) (j : W) :
    Ψ (c.sum fun i a => a • T i) (σ j) = c j := by
  classical
  simp only [Finsupp.sum, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply,
    smul_eq_mul, hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split
  · rfl
  · next h => exact (Finsupp.notMem_support_iff.mp h).symm

omit [Group G] in
open Classical in
/-- Evaluation depends only on the quotient class if the left ideal kills the
cyclic vector. -/
theorem coordinate [DecidableEq W] (hI : ∀ h ∈ I, Ψ h = 0)
    (hδ : ∀ i j, Ψ (T i) (σ j) = if i = j then 1 else 0)
    (h : H) {c : W →₀ A}
    (hc : Submodule.Quotient.mk (p := I) h =
      c.sum fun i a => a • Submodule.Quotient.mk (T i)) (j : W) :
    Ψ h (σ j) = c j := by
  let u := c.sum fun i a => a • T i
  have hu : Submodule.Quotient.mk (p := I) h = Submodule.Quotient.mk u := by
    change _ = I.mkQ u
    rw [hc]
    simp only [u, Finsupp.sum, map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
  have he := hI _ ((Submodule.Quotient.eq I).mp hu)
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  exact evaluate_sum hδ c j

omit [Group G] in
open Classical in
/-- Spanning and the delta evaluations give the kernel and unique coordinates,
even over a coefficient ring which is not a field. -/
theorem kernel_and_coordinates [DecidableEq W]
    (hspan : ∀ h : H, Submodule.Quotient.mk (p := I) h ∈
      Submodule.span A (Set.range fun i => Submodule.Quotient.mk (p := I) (T i)))
    (hI : ∀ h ∈ I, Ψ h = 0)
    (hδ : ∀ i j, Ψ (T i) (σ j) = if i = j then 1 else 0) :
    (∀ h, Ψ h = 0 ↔ h ∈ I) ∧
    ∀ h : H, ∃! c : W →₀ A, Submodule.Quotient.mk (p := I) h =
      c.sum fun i a => a • Submodule.Quotient.mk (T i) := by
  have existsC (h : H) : ∃ c : W →₀ A, Submodule.Quotient.mk (p := I) h =
      c.sum fun i a => a • Submodule.Quotient.mk (T i) := by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan h)
    exact ⟨c, hc.symm⟩
  constructor
  · intro h
    refine ⟨fun hz => ?_, hI h⟩
    obtain ⟨c, hc⟩ := existsC h
    have h0 : c = 0 := by
      ext j
      rw [← coordinate hI hδ h hc j, hz]
      rfl
    apply (Submodule.Quotient.mk_eq_zero I).mp
    rw [hc, h0]
    simp
  · intro h
    obtain ⟨c, hc⟩ := existsC h
    refine ⟨c, hc, fun c' hc' => ?_⟩
    ext j
    exact (coordinate hI hδ h hc' j).symm.trans (coordinate hI hδ h hc j)

/-- Two left equivariant and right invariant functions coincide once they agree
on representatives of the double cosets. -/
theorem ext_of_cells {P K : Subgroup G} {χ : G → A}
    (hcov : ∀ g, ∃ p ∈ P, ∃ j : W, ∃ k ∈ K, g = p * σ j * k)
    {f f' : G → A}
    (hf : (∀ g, ∀ z ∈ K, f (g * z) = f g) ∧ ∀ p ∈ P, ∀ g, f (p * g) = χ p * f g)
    (hf' : (∀ g, ∀ z ∈ K, f' (g * z) = f' g) ∧ ∀ p ∈ P, ∀ g, f' (p * g) = χ p * f' g)
    (he : ∀ j, f (σ j) = f' (σ j)) : f = f' := by
  funext g
  obtain ⟨p, hp, j, k, hk, rfl⟩ := hcov g
  rw [hf.1 _ _ hk, hf'.1 _ _ hk, hf.2 _ hp, hf'.2 _ hp, he]

open Classical in
/-- For a finite system of cells, the cyclic map realizes the entire space of
invariants. The sum of the Weyl vectors maps to the function with value one on
every representative. -/
theorem range_and_sum [DecidableEq W] [Finite W] {P K : Subgroup G} {χ : G → A}
    (hcov : ∀ g, ∃ p ∈ P, ∃ j : W, ∃ k ∈ K, g = p * σ j * k)
    (hinv : ∀ h, (∀ g, ∀ z ∈ K, Ψ h (g * z) = Ψ h g) ∧
      ∀ p ∈ P, ∀ g, Ψ h (p * g) = χ p * Ψ h g)
    (hδ : ∀ i j, Ψ (T i) (σ j) = if i = j then 1 else 0)
    (hχ : (∀ g, ∀ z ∈ K, χ (g * z) = χ g) ∧ ∀ p ∈ P, ∀ g, χ (p * g) = χ p * χ g)
    (hσ : ∀ j, χ (σ j) = 1) :
    Set.range Ψ = {f | (∀ g, ∀ z ∈ K, f (g * z) = f g) ∧ ∀ p ∈ P, ∀ g,
        f (p * g) = χ p * f g} ∧ Ψ (∑ᶠ i, T i) = χ := by
  classical
  let _ := Fintype.ofFinite W
  constructor
  · ext f
    constructor
    · rintro ⟨h, rfl⟩
      exact hinv h
    · intro hf
      let c : W →₀ A := Finsupp.equivFunOnFinite.symm (f ∘ σ)
      refine ⟨c.sum fun i a => a • T i, ext_of_cells hcov (hinv _) hf fun j => ?_⟩
      rw [evaluate_sum hδ]
      exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (f ∘ σ)) j
  · apply ext_of_cells hcov (hinv _) hχ
    intro j
    rw [finsum_eq_sum_of_fintype, map_sum, Finset.sum_apply, hσ]
    simp [hδ]

end Evaluation

end Bernstein

universe i x y r w

namespace Transport

variable {D : BasedDatum.{i,x,y}} {R T : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ c₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

open Classical in
/-- With the identity as representative of the identity cell, evaluation at one
is the linear form defined via unique coordinates in the quotient. -/
theorem bernsteinForm_eq_eval {G : Type*} [Group G]
    (Ψ : t.Hecke v₀ c₀ (t.Heights e T) →ₗ[t.Heights e T] (G → t.Heights e T))
    (σ : t.Spherical v₀ → G) (h1 : σ ⟨1, rfl⟩ = 1)
    (hI : ∀ h ∈ t.bernsteinIdeal v₀ c₀ e T, Ψ h = 0)
    (hδ : ∀ i j : t.Spherical v₀, Ψ (t.heckeBasis v₀ c₀ _ i.1) (σ j) =
      if i = j then 1 else 0)
    (hcoord : ∀ h : t.Hecke v₀ c₀ (t.Heights e T), ∃! c : t.Spherical v₀ →₀ t.Heights e T,
      Submodule.Quotient.mk (p := t.bernsteinIdeal v₀ c₀ e T) h =
        c.sum (fun n a => a • Submodule.Quotient.mk (t.heckeBasis v₀ c₀ _ n.1)))
    (h : t.Hecke v₀ c₀ (t.Heights e T)) : Ψ h 1 = t.bernsteinForm v₀ c₀ e T h := by
  rw [bernsteinForm, dite_eq_left (hcoord h), ← h1]
  exact Bernstein.coordinate (T := fun i : t.Spherical v₀ => t.heckeBasis v₀ c₀ _ i.1)
    hI hδ h (hcoord h).exists.choose_spec ⟨1, rfl⟩

end Transport
end Langlands.Endoscopy.Weighted.Facet
