import Langlands.Analysis.Meromorphic.TwistedIntegralContinuation

/-! # Continuation values of a function that is an explicit factor times another

Let `X` be a complex vector space, `J_L`, `J_G : X → ℂ` two functions defined on regions
`C_L`, `C_G ⊆ X`, and `fac : X → ℂ` a function meromorphic in linear coordinates. Assume
`IsConvexHolomorphicOn J_L C_L`: in every complex linear coordinate system `C_L` is convex and
`J_L` is holomorphic on its interior. If `J_G = fac · J_L` on a nonempty subset of `C_L ∩ C_G`
that is open in linear coordinates, then every value `v` of the meromorphic continuation of `J_L`
from `C_L` at a point `ω₀` where `fac` is holomorphic gives the value `fac ω₀ · v` of the
continuation of `J_G` from `C_G` (`HasContinuationValue.mul_factor`). In the applications the
identity `J_G = fac · J_L` is only known on a part `Z` of the space, which need not meet the set
on which the given continuation of `J_L` is known to agree with `J_L`;
`HasContinuationValue.mul_factor_of_shift` treats the case in which `C_L` is invariant under a
set of translations that move every point into `Z`, under the same assumption on `J_L` and `C_L`.

The factors of the applications are products of exponentials and inverses of affine functions;
the module shows that these are meromorphic in linear coordinates
(`isMeromorphicInCoordinatesOn_cexp_affine`, `isMeromorphicInCoordinatesOn_inv_affine`,
`isMeromorphicInCoordinatesOn_finsetProd`).

This is the formal part of the factorization of Lapid's regularized integral `I_Q` through the
Levi integral; Lapid 2011, §7, p.324, uses this factorization for the summands of `J_1(T, ω)`. -/

noncomputable section

open Set
open scoped Manifold

set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

/-! ### Meromorphy of exponentials and inverses of affine functions -/

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The set on which an affine function `s ↦ c + ℓ(s)` that is not identically zero does not
vanish is dense: a zero `s₀` is the limit of the points `s₀ + t (s₁ − s₀)`, `t → 0`, at which the
function takes the values `t (c + ℓ(s₁))`. -/
theorem dense_setOf_affine_ne_zero_of_exists (ℓ : E →ₗ[ℂ] ℂ) (c : ℂ) (h : ∃ s, c + ℓ s ≠ 0) :
    Dense {s : E | c + ℓ s ≠ 0} := by
  obtain ⟨s₁, hs₁⟩ := h
  intro s₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases h0 : c + ℓ s₀ = 0
  · have hpos : 0 < ‖s₁ - s₀‖ + 1 := by positivity
    set t : ℝ := ε / (2 * (‖s₁ - s₀‖ + 1)) with ht
    have htpos : 0 < t := div_pos hε (by positivity)
    refine ⟨s₀ + (t : ℂ) • (s₁ - s₀), ?_, ?_⟩
    · change c + ℓ (s₀ + (t : ℂ) • (s₁ - s₀)) ≠ 0
      have hval : c + ℓ (s₀ + (t : ℂ) • (s₁ - s₀)) = (t : ℂ) * (c + ℓ s₁) := by
        have h0' : ℓ s₀ = -c := by linear_combination h0
        rw [map_add, map_smul, map_sub, smul_eq_mul, h0']
        ring
      rw [hval]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htpos.ne') hs₁
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg htpos.le, ht]
      have h1 : ε / (2 * (‖s₁ - s₀‖ + 1)) * ‖s₁ - s₀‖ ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [norm_nonneg (s₁ - s₀)]
      linarith
  · exact ⟨s₀, h0, by simpa using hε⟩

variable [FiniteDimensional ℂ E]

/-- The inverse of an affine function that is not identically zero is meromorphic, with domain
of holomorphy the complement of its zero set. -/
theorem isMeromorphicOn_inv_affine (ℓ : E →ₗ[ℂ] ℂ) (c : ℂ) (h : ∃ s, c + ℓ s ≠ 0) :
    IsMeromorphicOn 𝓘(ℂ, E) (fun s => (c + ℓ s)⁻¹) {s : E | c + ℓ s ≠ 0} := by
  have hd : Differentiable ℂ fun s : E => c + ℓ s :=
    (differentiable_const c).add ℓ.toContinuousLinearMap.differentiable
  rw [isMeromorphicOn_iff]
  refine ⟨isOpen_ne_fun hd.continuous continuous_const, dense_setOf_affine_ne_zero_of_exists ℓ c h,
    hd.differentiableOn.inv fun s hs => hs, fun s₀ => ?_⟩
  obtain ⟨s₁, hs₁⟩ := h
  exact ⟨univ, isOpen_univ, isConnected_univ, mem_univ _, fun s => c + ℓ s, fun _ => 1,
    hd.differentiableOn, ⟨s₁, mem_univ _, hs₁⟩, differentiableOn_const 1,
    fun s hs => mul_inv_cancel₀ hs.1⟩

end Flat

section Coordinates

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

/-- The exponential of an affine function is meromorphic in linear coordinates, with domain of
holomorphy the whole space. -/
theorem isMeromorphicInCoordinatesOn_cexp_affine (L : X →ₗ[ℂ] ℂ) (c : ℂ) :
    IsMeromorphicInCoordinatesOn (fun ω => Complex.exp (c + L ω)) univ :=
  isMeromorphicInCoordinatesOn_univ fun _ e =>
    ((differentiable_const c).add
      (L.comp e.toLinearMap).toContinuousLinearMap.differentiable).cexp

/-- The inverse of an affine function that is not identically zero is meromorphic in linear
coordinates, with domain of holomorphy the complement of its zero set. -/
theorem isMeromorphicInCoordinatesOn_inv_affine (L : X →ₗ[ℂ] ℂ) (c : ℂ)
    (h : ∃ ω, c + L ω ≠ 0) :
    IsMeromorphicInCoordinatesOn (fun ω => (c + L ω)⁻¹) {ω : X | c + L ω ≠ 0} := by
  refine ⟨inferInstance, fun n e => ?_⟩
  obtain ⟨ω₁, hω₁⟩ := h
  exact isMeromorphicOn_inv_affine (L.comp e.toLinearMap) c
    ⟨e.symm ω₁, by simpa using hω₁⟩

/-- A finite product of functions meromorphic in linear coordinates is meromorphic in linear
coordinates on the intersection of the domains of holomorphy. -/
theorem isMeromorphicInCoordinatesOn_finsetProd {κ : Type*} (s : Finset κ) {f : κ → X → ℂ}
    {U : κ → Set X} (hf : ∀ a ∈ s, IsMeromorphicInCoordinatesOn (f a) (U a)) :
    IsMeromorphicInCoordinatesOn (fun ω => ∏ a ∈ s, f a ω) (⋂ a ∈ s, U a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, iInter_of_empty, iInter_univ]
    exact isMeromorphicInCoordinatesOn_const 1
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    rw [Finset.set_biInter_insert]
    have h2 : (fun ω => ∏ b ∈ insert a s, f b ω) = f a * fun ω => ∏ b ∈ s, f b ω := by
      funext ω
      rw [Finset.prod_insert ha, Pi.mul_apply]
    rw [h2]
    exact h1

end Coordinates

/-! ### Continuation values of a product -/

section Abstract

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- **Continuation values of an explicit factor times a function.** Assume
`IsConvexHolomorphicOn J_L C_L` (in every linear coordinate system `C_L` is convex and `J_L` is
holomorphic on its interior), and let `fac` be meromorphic in linear coordinates with domain of
holomorphy `U_f`. Suppose that on a nonempty set `W ⊆ C_L ∩ C_G`, open in linear coordinates,
`J_G = fac · J_L`. If `v` is a value at `ω₀ ∈ U_f` of the continuation of `J_L` from `C_L`, then
`fac ω₀ · v` is a value at `ω₀` of the continuation of `J_G` from `C_G`: if `I` continues `J_L`
with domain of holomorphy `U`, then `fac · I` is meromorphic with domain `U_f ∩ U` and agrees
with `J_G` on the nonempty set `W ∩ U`, because `I = J_L` there
(`IsConvexHolomorphicOn.eq_of_isMeromorphicInCoordinatesOn`). -/
theorem HasContinuationValue.mul_factor {JL JG fac : X → ℂ} {CL CG Uf : Set X}
    (hJ : IsConvexHolomorphicOn JL CL) (hfac : IsMeromorphicInCoordinatesOn fac Uf)
    {W : Set X} (hWo : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (e ⁻¹' W))
    (hWne : W.Nonempty) (hW : ∀ ω ∈ W, ω ∈ CL ∧ ω ∈ CG ∧ JG ω = fac ω * JL ω)
    {ω₀ : X} {v : ℂ} (hω₀ : ω₀ ∈ Uf) (h : HasContinuationValue JL CL ω₀ v) :
    HasContinuationValue JG CG ω₀ (fac ω₀ * v) := by
  obtain ⟨I, U, W₀, hI, hω₀U, hv, hW₀o, hW₀ne, hW₀⟩ := h
  have heq := hJ.eq_of_isMeromorphicInCoordinatesOn hI hW₀o hW₀ne hW₀ hWo
    (fun ω hω => (hW ω hω).1)
  have hUod := hI.isOpenDenseInCoordinates
  refine ⟨fac * I, Uf ∩ U, W ∩ U, hfac.mul hI, ⟨hω₀, hω₀U⟩, ?_, fun n e => ?_, ?_, ?_⟩
  · rw [Pi.mul_apply, hv]
  · rw [preimage_inter]
    exact (hWo n e).inter (hUod n e).1
  · have : FiniteDimensional ℂ X := hI.1
    let e : (Fin (Module.finrank ℂ X) → ℂ) ≃ₗ[ℂ] X := (Module.finBasis ℂ X).equivFun.symm
    obtain ⟨ω₁, hω₁⟩ := hWne
    have hne : (e ⁻¹' W).Nonempty := ⟨e.symm ω₁, by simpa using hω₁⟩
    obtain ⟨z, hzW, hzU⟩ := (hUod _ e).2.inter_open_nonempty _ (hWo _ e) hne
    exact ⟨e z, hzW, hzU⟩
  · intro ω hω
    refine ⟨(hW ω hω.1).2.1, ?_⟩
    rw [Pi.mul_apply, heq ω hω.2 hω.1, (hW ω hω.1).2.2]

/-- **Continuation values of an explicit factor times a function, with translations.** Assume
`IsConvexHolomorphicOn J_L C_L` (in every linear coordinate system `C_L` is convex and `J_L` is
holomorphic on its interior), and let `fac` be meromorphic in linear coordinates with domain of
holomorphy `U_f`. Let `Z` be a set open in linear coordinates such that `J_G = fac · J_L`
on `C_L ∩ Z ⊆ C_G`, and let `N` be a set of translations preserving `C_L` such that every point
has a translate by an element of `N` in `Z`. If `v` is a value at `ω₀ ∈ U_f` of the continuation
of `J_L` from `C_L`, then `fac ω₀ · v` is a value at `ω₀` of the continuation of `J_G` from
`C_G`. Indeed, if the given continuation agrees with `J_L` on the nonempty open set `W₀ ⊆ C_L`
and `η ∈ N` moves a point of `W₀` into `Z`, then `(W₀ + η) ∩ Z` is nonempty, open and contained
in `C_L ∩ Z`, and `HasContinuationValue.mul_factor` applies. -/
theorem HasContinuationValue.mul_factor_of_shift {JL JG fac : X → ℂ} {CL CG Uf Z : Set X}
    (hJ : IsConvexHolomorphicOn JL CL) (hfac : IsMeromorphicInCoordinatesOn fac Uf)
    (hZo : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (e ⁻¹' Z))
    (N : Set X) (hN : ∀ η ∈ N, ∀ ω ∈ CL, ω + η ∈ CL) (hZN : ∀ ω, ∃ η ∈ N, ω + η ∈ Z)
    (hB : ∀ ω ∈ CL, ω ∈ Z → ω ∈ CG ∧ JG ω = fac ω * JL ω)
    {ω₀ : X} {v : ℂ} (hω₀ : ω₀ ∈ Uf) (h : HasContinuationValue JL CL ω₀ v) :
    HasContinuationValue JG CG ω₀ (fac ω₀ * v) := by
  obtain ⟨I, U, W₀, hI, hω₀U, hv, hW₀o, ⟨ω₁, hω₁⟩, hW₀⟩ := id h
  obtain ⟨η, hη, hηZ⟩ := hZN ω₁
  refine HasContinuationValue.mul_factor hJ hfac (W := {ω | ω - η ∈ W₀} ∩ Z) (fun n e => ?_)
    ⟨ω₁ + η, by simpa using hω₁, hηZ⟩ ?_ hω₀ h
  · rw [preimage_inter]
    refine IsOpen.inter ?_ (hZo n e)
    have hpre : e ⁻¹' {ω | ω - η ∈ W₀} = (fun z => z - e.symm η) ⁻¹' (e ⁻¹' W₀) := by
      ext z
      simp only [mem_preimage, mem_ofPred_eq, map_sub, LinearEquiv.apply_symm_apply]
    rw [hpre]
    exact (hW₀o n e).preimage (continuous_id.sub continuous_const)
  · rintro ω ⟨hω, hωZ⟩
    have hC : ω ∈ CL := by
      have h1 := hN η hη _ (hW₀ _ hω).1
      rwa [sub_add_cancel] at h1
    exact ⟨hC, hB ω hC hωZ⟩

end Abstract

end Langlands.Analysis.Meromorphic
