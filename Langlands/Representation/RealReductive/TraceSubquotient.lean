import Langlands.Analysis.OperatorTraceOrthogonalCompression
import Langlands.Representation.RealReductive.IntegratedOperator
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Traces on closed invariant subspaces and quotients

A trace-class integrated operator is transported along a bounded linear isomorphism that
intertwines the integrand, with the same trace. Along a closed invariant subspace and its
quotient, the trace of an integrated operator splits as the sum of the traces of the two
integrated operators.
-/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals

set_option autoImplicit false

namespace Langlands.RealReductive

section Conjugation

variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Let `A` on `E` be trace class and the vectorwise integral of `f(h) a(h)` over `H`. If a
bounded linear isomorphism `e : E → F` carries each `a(h)` to `π(h)`, then the integrated
operator of `π` on `H` is `e A e⁻¹`, which is trace class with the trace of `A`. -/
theorem hasTraceOn_of_conj (π : G →* (F →L[ℂ] F)) (H : Subgroup G) [MeasurableSpace H]
    [BorelSpace H] (μ : Measure H) (f : G → ℂ) (a : H → E →L[ℂ] E) (A : E →L[ℂ] E)
    (hA : IsTraceClass A)
    (hint : ∀ x : E, Integrable (fun h : H => f (h : G) • a h x) μ ∧
      A x = ∫ h : H, f (h : G) • a h x ∂μ)
    (e : E ≃L[ℂ] F) (he : ∀ (h : H) (x : E), π (h : G) (e x) = e (a h x)) :
    HasTraceOn π H μ f (operatorTrace A) := by
  have hcyc := operatorTraceCyclicity E F A (e : E →L[ℂ] F) (e.symm : F →L[ℂ] E) hA
  refine ⟨((e : E →L[ℂ] F).comp A).comp (e.symm : F →L[ℂ] E), hcyc.1, ?_, ?_⟩
  · rw [hcyc.2.2]
    congr 1
    ext x
    simp
  · intro y
    have hfun : (fun h : H => f (h : G) • π (h : G) y) =
        fun h : H => (e : E →L[ℂ] F) (f (h : G) • a h (e.symm y)) := by
      funext h
      rw [map_smul]
      congr 1
      simpa using he h (e.symm y)
    rw [hfun]
    refine ⟨(e : E →L[ℂ] F).integrable_comp (hint (e.symm y)).1, ?_⟩
    rw [ContinuousLinearMap.integral_comp_comm _ (hint (e.symm y)).1, ← (hint (e.symm y)).2]
    rfl

/-- A trace is transported along a bounded linear isomorphism intertwining two actions. -/
theorem hasTraceOn_of_continuousLinearEquiv (σ : G →* (E →L[ℂ] E)) (π : G →* (F →L[ℂ] F))
    (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ) (c : ℂ)
    (e : E ≃L[ℂ] F) (he : ∀ (g : G) (x : E), π g (e x) = e (σ g x))
    (hc : HasTraceOn σ H μ f c) : HasTraceOn π H μ f c := by
  obtain ⟨T, hT, rfl, hTint⟩ := hc
  exact hasTraceOn_of_conj π H μ f (fun h => σ (h : G)) T hT hTint e (fun h x => he h x)

end Conjugation

section Subquotient

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Additivity of traces along a closed invariant subspace.** Let `0 → W → V → Q → 0` be an
exact sequence of bounded intertwiners of Hilbert representations. If the integrated operator
of `V` on `H` is trace class with trace `c`, then those of `W` and `Q` are trace class, with
traces `a` and `b` such that `c = a + b`. -/
theorem hasTraceOn_subquotient (W V Q : HilbertRepresentation G) (H : Subgroup G)
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ)
    (i : W.Space →L[ℂ] V.Space) (q : V.Space →L[ℂ] Q.Space)
    (hi : ∀ g x, i (W.action g x) = V.action g (i x))
    (hq : ∀ g x, q (V.action g x) = Q.action g (q x))
    (hinj : Function.Injective i) (hsurj : Function.Surjective q)
    (hex : LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap)
    (c : ℂ) (hc : HasTraceOn V.action H μ f c) :
    ∃ a b, HasTraceOn W.action H μ f a ∧ HasTraceOn Q.action H μ f b ∧ c = a + b := by
  obtain ⟨T, hT, rfl, hTint⟩ := hc
  set S : Submodule ℂ V.Space := LinearMap.ker q.toLinearMap with hSdef
  have hSclosed : IsClosed (S : Set V.Space) := q.isClosed_ker
  have : CompleteSpace S := hSclosed.completeSpace_coe
  have hSinv : ∀ (g : G) (x : S), V.action g (x : V.Space) ∈ S := by
    intro g x
    change q (V.action g x) = 0
    rw [hq]
    have hx : q (x : V.Space) = 0 := x.2
    rw [hx, map_zero]
  obtain ⟨hTS, hTSc, hsum⟩ := operatorTrace_orthogonalCompression_add S T hT
  refine ⟨operatorTrace (orthogonalCompression S T),
    operatorTrace (orthogonalCompression Sᗮ T), ?_, ?_, hsum⟩
  · -- the subspace: `W ≅ S` through `i`
    have hmem : ∀ x, i x ∈ S := fun x => by
      have hx : i x ∈ LinearMap.range i.toLinearMap := ⟨x, rfl⟩
      rwa [hex] at hx
    let iS : W.Space →L[ℂ] S := i.codRestrict S hmem
    have hiS : ∀ x, ((iS x : S) : V.Space) = i x := fun x => rfl
    have hker : LinearMap.ker (iS : W.Space →ₗ[ℂ] S) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      have hxy' : iS x = iS y := hxy
      exact hinj (by rw [← hiS, ← hiS, hxy'])
    have hrange : LinearMap.range (iS : W.Space →ₗ[ℂ] S) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro s
      have hs : (s : V.Space) ∈ LinearMap.range i.toLinearMap := by
        rw [hex]
        exact s.2
      obtain ⟨x, hx⟩ := hs
      exact ⟨x, Subtype.ext hx⟩
    let e : S ≃L[ℂ] W.Space := (ContinuousLinearEquiv.ofBijective iS hker hrange).symm
    have hie : ∀ s : S, i (e s) = (s : V.Space) := fun s => by
      rw [← hiS]
      exact congrArg Subtype.val
        (ContinuousLinearEquiv.ofBijective_apply_symm_apply iS hker hrange s)
    refine hasTraceOn_of_conj W.action H μ f
      (fun h => orthogonalCompression S (V.action (h : G))) (orthogonalCompression S T) hTS
      (orthogonalCompression_apply_integral S T (fun h : H => V.action (h : G))
        (fun h : H => f (h : G)) hTint) e ?_
    intro h s
    apply hinj
    rw [hi, hie, hie, subtype_orthogonalCompression_apply S _ (fun x => hSinv (h : G) x)]
  · -- the quotient: `Sᗮ ≅ Q` through `q`
    have hqP : ∀ y : V.Space, q y = q (Sᗮ.orthogonalProjectionOnto y : V.Space) := by
      intro y
      have hy := S.starProjection_add_starProjection_orthogonal y
      have h0 : q (S.starProjection y) = 0 := S.starProjection_apply_mem y
      calc q y = q (S.starProjection y + Sᗮ.starProjection y) := by rw [hy]
        _ = q (Sᗮ.starProjection y) := by rw [map_add, h0, zero_add]
        _ = q (Sᗮ.orthogonalProjectionOnto y : V.Space) := rfl
    let j : Sᗮ →L[ℂ] Q.Space := q.comp Sᗮ.subtypeL
    have hker : LinearMap.ker (j : Sᗮ →ₗ[ℂ] Q.Space) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro s hs
      have hsS : (s : V.Space) ∈ S := hs
      have hmem : (s : V.Space) ∈ S ⊓ Sᗮ := ⟨hsS, s.2⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    have hrange : LinearMap.range (j : Sᗮ →ₗ[ℂ] Q.Space) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨Sᗮ.orthogonalProjectionOnto x, (hqP x).symm⟩
    let e : Sᗮ ≃L[ℂ] Q.Space := ContinuousLinearEquiv.ofBijective j hker hrange
    refine hasTraceOn_of_conj Q.action H μ f
      (fun h => orthogonalCompression Sᗮ (V.action (h : G))) (orthogonalCompression Sᗮ T) hTSc
      (orthogonalCompression_apply_integral Sᗮ T (fun h : H => V.action (h : G))
        (fun h : H => f (h : G)) hTint) e ?_
    intro h s
    change Q.action (h : G) (q s) = q (orthogonalCompression Sᗮ (V.action (h : G)) s : V.Space)
    rw [← hq, hqP]
    rfl

end Subquotient

end Langlands.RealReductive
