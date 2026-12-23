import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMomentCasimir
import Langlands.Representation.Archimedean.FormalAdjointCommutant
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Formal adjoints of scalar tests on smooth Hom Casimir polynomials -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.FiniteVectors Module
  _root_.Polynomial
open scoped _root_.InnerProductSpace ComplexConjugate

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
  (π : HilbertRepresentation.{v,b} G) (E : Type*) [AddCommGroup E] [Module ℂ E]

local notation "V" => HilbertSmooth R π
local notation "ι" => HilbertSmooth.derivative R π []
local notation "H" => E →ₗ[ℂ] V
local notation "D" => HilbertSmooth.operator R π
local notation "A" => HilbertSmooth.action R π

/-- Endomorphisms whose matrix entries on rank-one inputs admit smooth
formal adjoints in the Hilbert space variable. -/
def smoothAdjointTests : Submodule ℂ (End ℂ (H)) where
  carrier := {T | ∀ (φ : E →ₗ[ℂ] ℂ) (e : E) (y : V), ∃ z : V, ∀ x : V,
    ⟪ι y, ι (T (φ.smulRight x) e)⟫_ℂ = ⟪ι z, ι x⟫_ℂ}
  zero_mem' := fun _ _ _ => ⟨0, fun _ => by simp⟩
  add_mem' := by
    intro T S hT hS φ e y
    obtain ⟨z, hz⟩ := hT φ e y
    obtain ⟨w, hw⟩ := hS φ e y
    exact ⟨z + w, fun x => by simp only [LinearMap.add_apply, map_add, inner_add_right,
      inner_add_left, hz, hw]⟩
  smul_mem' := by
    intro c T hT φ e y
    obtain ⟨z, hz⟩ := hT φ e y
    exact ⟨conj c • z, fun x => by simp only [LinearMap.smul_apply, map_smul, inner_smul_right,
      inner_smul_left, starRingEnd_apply, star_star, hz]⟩

theorem one_mem_smoothAdjointTests : (1 : End ℂ (H)) ∈ smoothAdjointTests R π E := by
  intro φ e y
  exact ⟨conj (φ e) • y, fun x => by simp [mul_comm]⟩

theorem inner_smooth_operator (hπ : π.IsUnitary) (X : R.lieAlgebra) (x y : V) :
    ⟪ι y, ι (D X x)⟫_ℂ = -⟪ι (D X y), ι x⟫_ℂ := by
  have dx := hasDerivAt_action_exp_smul π
    (hasLieDerivativeFrechet_of_mem (HilbertSmooth.toSmooth R π x).2 X) 0
  have dy := hasDerivAt_action_exp_smul π
    (hasLieDerivativeFrechet_of_mem (HilbertSmooth.toSmooth R π y).2 X) 0
  simp only [zero_smul, R.exp_zero, map_one] at dx dy
  have d := dy.inner ℂ dx
  have he : (fun t : ℝ => ⟪π.action (R.exp (t • X)) (ι y), π.action (R.exp (t • X)) (ι x)⟫_ℂ) =
      fun _ => ⟪ι y, ι x⟫_ℂ := funext fun _ => hπ _ _ _
  have hd := (show HasDerivAt (fun t : ℝ =>
      ⟪π.action (R.exp (t • X)) (ι y), π.action (R.exp (t • X)) (ι x)⟫_ℂ) _ 0 from d)
  rw [he, zero_smul, R.exp_zero, map_one] at hd
  exact eq_neg_iff_add_eq_zero.mpr (hd.unique (hasDerivAt_const _ _))

variable {E}

theorem mul_derivative_mem_smoothAdjointTests (hπ : π.IsUnitary)
    (d : R.lieAlgebra → End ℂ E) (X : R.lieAlgebra) (T : End ℂ (H))
    (hT : T ∈ smoothAdjointTests R π E) :
    T * smoothHomDerivative R π d X ∈ smoothAdjointTests R π E := by
  intro φ e y
  obtain ⟨z, hz⟩ := hT φ e y
  obtain ⟨w, hw⟩ := hT (φ.comp (d X)) e y
  refine ⟨-D X z - w, fun x => ?_⟩
  have h : smoothHomDerivative R π d X (φ.smulRight x) =
      φ.smulRight (D X x) - (φ.comp (d X)).smulRight x := by
    ext a
    simp [smoothHomDerivative]
  rw [End.mul_apply, h, map_sub, LinearMap.sub_apply, map_sub, inner_sub_right, hz, hw,
    inner_smooth_operator R π hπ, map_sub, map_neg, inner_sub_left, inner_neg_left]

theorem aeval_mem_smoothAdjointTests (hπ : π.IsUnitary)
    (d : R.lieAlgebra → End ℂ E) (p : ℂ[X]) :
    aeval (smoothHomCasimir R π d) p ∈ smoothAdjointTests R π E := by
  let S := smoothAdjointTests R π E
  have hpow (n : ℕ) : smoothHomCasimir R π d ^ n ∈ S := by
    induction n with
    | zero => rw [pow_zero]; exact one_mem_smoothAdjointTests R π E
    | succ n ih =>
      rw [pow_succ]
      conv_rhs => rhs; unfold smoothHomCasimir
      rw [Finset.mul_sum]
      refine S.sum_mem fun i _ => ?_
      rw [← mul_assoc]
      exact mul_derivative_mem_smoothAdjointTests R π hπ d _ _
        (mul_derivative_mem_smoothAdjointTests R π hπ d _ _ ih)
  induction p using _root_.Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact S.smul_mem c (hpow n)

private theorem smooth_inner_eq_zero_of_orbit (hirr : π.IsIrreducible)
    (u : V) (hu : ι u ≠ 0) (z : V) (hz : ∀ g : G, ⟪ι z, ι (A g u)⟫_ℂ = 0) (x : V) :
    ⟪ι z, ι x⟫_ℂ = 0 := by
  let ρ : Representation ℂ G π.Space := π.toFrechet.linearRepresentation
  let W := orbitSpan ρ (ι u)
  have hd : Dense (W : Set π.Space) := by
    apply FormalAdjointCommutant.dense_of_invariant π.action hirr W
    · exact fun g _ hw => (orbitSubrepresentation ρ (ι u)).apply_mem_toSubmodule g hw
    · intro h
      have hmem : ι u ∈ W := self_mem_orbitSpan ρ (ι u)
      rw [h] at hmem
      exact hu hmem
  have hW : W ≤ LinearMap.ker (innerSL ℂ (ι z)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact hz g
  have hc : IsClosed {w : π.Space | ⟪ι z, w⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact hc.closure_subset_iff.mpr (show (W : Set π.Space) ⊆ _ from fun _ hw => hW hw) (hd (ι x))

/-- For an equivariant operator with smooth adjoint tests, vanishing on all
rank-one maps into one nonzero line suffices. -/
theorem eq_zero_of_smoothAdjointTests [FiniteDimensional ℂ E] (hirr : π.IsIrreducible)
    (ε : Representation ℂ G E) (T : End ℂ (H)) (hT : T ∈ smoothAdjointTests R π E)
    (hcomm : ∀ g f, T (ε.linHom (A) g f) = ε.linHom (A) g (T f))
    (u : V) (hu : ι u ≠ 0) (h : ∀ φ : E →ₗ[ℂ] ℂ, T (φ.smulRight u) = 0) : T = 0 := by
  have hg (φ : E →ₗ[ℂ] ℂ) (g : G) : T (φ.smulRight (A g u)) = 0 := by
    have he : φ.smulRight (A g u) =
        ε.linHom (A) g ((φ.comp (ε g)).smulRight u) := by
      ext e
      simp [Representation.linHom_apply]
    rw [he, hcomm, h, map_zero]
  have hr (φ : E →ₗ[ℂ] ℂ) (x : V) : T (φ.smulRight x) = 0 := by
    apply LinearMap.ext
    intro e
    let y := T (φ.smulRight x) e
    obtain ⟨z, hz⟩ := hT φ e y
    have hgo (g : G) : ⟪ι z, ι (A g u)⟫_ℂ = 0 := by rw [← hz, hg]; simp
    have hy : ι y = 0 := inner_self_eq_zero.mp
      ((hz x).trans (smooth_inner_eq_zero_of_orbit R π hirr u hu z hgo x))
    apply (HilbertSmooth.toSmooth R π).injective
    exact Subtype.ext hy
  apply LinearMap.ext
  intro f
  let B := Module.finBasis ℂ E
  have hf : f = ∑ i, (B.coord i).smulRight (f (B i)) := by
    apply LinearMap.ext
    intro e
    simpa only [LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul,
      Module.Basis.coord_apply] using (congrArg f (B.sum_repr e)).symm
  rw [hf, map_sum]
  simp only [hr, Finset.sum_const_zero, LinearMap.zero_apply]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
