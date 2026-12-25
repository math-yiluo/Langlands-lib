import Langlands.Stabilization.Spectral.InvariantSupport

/-! # Vanishing outside the twisted invariance equations -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing
open Langlands.TraceFormula Langlands.Analysis Langlands.Archimedean Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace

section Representation

variable {M : Type} [Group M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {HM : Type} [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  {N : Type} [Group N] [TopologicalSpace N] [ChartedSpace HM N] [LieGroup I ∞ N]
  [LieGroup I (minSmoothness ℝ 3) N] {inc : N →* M} {θ : M ≃* M} {χ : M →* Circle}
  {ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I N)) →ₐ[ℂ] ℂ}
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Representation ℂ M H} {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖}
  {U : H ≃ₗᵢ[ℂ] H} {K GV : Subgroup M} {c : M → ℂ}

/-- Compare eigenvalues on a smooth fixed vector and its image. -/
private theorem invariant_of_selected_image
    (hθK : ∀ k, θ k ∈ K ↔ k ∈ K) (hθGV : ∀ g ∈ GV, θ g ∈ GV)
    (hχK : ∀ k ∈ K, χ k = 1) (htrans : ∀ g ∈ GV, ∃ s, IsDoubleCosetTransversal K g s)
    (hU : TwistCovariant ρ θ χ U) {W : Submodule ℂ H}
    (h : IsSelectedIrreducible I ρ hρ inc ν K GV c W)
    (h' : IsSelectedIrreducible I ρ hρ inc ν K GV c (twistImage U W)) :
    (∀ g ∈ GV, c (θ g) = (χ g : ℂ) * c g) ∧ CompatibleInfinitesimal I inc θ χ ν := by
  obtain ⟨v, hv, hv0, hvK, hvs⟩ := h.2.1
  have hUv : U v ∈ twistImage U W := Submodule.mem_map_of_mem hv
  have hne : U v ≠ 0 := fun e => hv0 (by simpa using congrArg U.symm e)
  constructor
  · intro g hg
    obtain ⟨s, hs⟩ := htrans g hg
    have hfix : ∀ k ∈ K, ρ k (U v) = U v := by
      intro k hk
      have hk' : θ.symm k ∈ K := (hθK _).1 (by simpa)
      have he := hU (θ.symm k) v
      rwa [MulEquiv.apply_symm_apply, hvK _ hk', hχK _ hk', Circle.coe_one, one_smul] at he
    have hsum := h'.2.2.2 (θ g) (hθGV g hg) _ (hs.map θ hθK) (U v) hUv hfix
    rw [Finset.sum_map] at hsum
    apply smul_left_injective ℂ hne
    calc c (θ g) • U v = ∑ y ∈ s, ρ (θ y) (U v) := hsum.symm
      _ = ∑ y ∈ s, (χ g : ℂ) • U (ρ y v) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have he : χ y = χ g := by
          obtain ⟨k, hk, l, hl, rfl⟩ := hs.1 y hy
          rw [map_mul, map_mul, hχK _ hk, hχK _ hl, one_mul, mul_one]
        rw [hU, he]
      _ = ((χ g : ℂ) * c g) • U v := by
        rw [← Finset.smul_sum, ← map_sum, h.2.2.2 g hg s hs v hv hvK, map_smul, mul_smul]
  · intro σ hσ hinc hχ φ hφ hφc z
    let T : H →L[ℂ] H := U.toContinuousLinearEquiv.toContinuousLinearMap
    have hT : ∀ g x, T (archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) inc g x) =
        archimedeanAction ρ hρ inc (σ g) (T x) := fun g x => by
      change U ((χ (inc g) : ℂ) • ρ (inc g) x) = ρ (inc (σ g)) (U x)
      rw [hinc, hU, LinearIsometryEquiv.map_smul]
    have hvs' := (isSmoothVector_characterTwist_iff I hρ hχ v).2 hvs
    have him := h'.2.2.1 z (twistedSmoothMap I _ _ σ hσ T hT ⟨v, hvs'⟩) hUv
    rw [envelopingAction_twistedSmoothMap I _ _ σ hσ T hT φ hφ, coe_twistedSmoothMap,
      envelopingAction_characterTwist I hρ hχ _ _ hvs hvs'] at him
    have hz := h.2.2.1 (shiftedCentral I hχ φ hφc z) ⟨v, hvs⟩ hv
    rw [coe_shiftedCentral] at hz
    change T ((SmoothVectorManifold.envelopingAction I (archimedeanAction ρ hρ inc)
      (characterShift (twistDifferential I χ inc) (twistDifferential_lie I hχ) (φ z))
        ⟨v, hvs⟩ : H)) = ν z • T v at him
    rw [hz, map_smul] at him
    exact smul_left_injective ℂ hne him

/-- Translate the twisted representative back to the fixed origin. -/
private theorem remove_inner_twist {a : M} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hU : TwistCovariant ρ (adjoint θ a) χ U) :
    TwistCovariant ρ θ χ (U.trans (representationIsometry ρ hρ a⁻¹)) := by
  intro g x
  change ρ (θ g) (ρ a⁻¹ (U x)) = (χ g : ℂ) • ρ a⁻¹ (U (ρ g x))
  rw [← map_smul, ← hU, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
    ← map_mul, adjoint_apply, ← mul_assoc, inv_mul_cancel_left]

variable [CompleteSpace H]

/-- The integrated action preserves the isotypic part reached by the twist.
If the label fails invariance, that part is orthogonal to the entire selection. -/
private theorem compression_eq_zero_of_failure
    (hθK : ∀ k, θ k ∈ K ↔ k ∈ K) (hθGV : ∀ g ∈ GV, θ g ∈ GV)
    (hχK : ∀ k ∈ K, χ k = 1) (htrans : ∀ g ∈ GV, ∃ s, IsDoubleCosetTransversal K g s)
    (hn : ¬ ((∀ g ∈ GV, c (θ g) = (χ g : ℂ) * c g) ∧ CompatibleInfinitesimal I inc θ χ ν))
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) {a : M} (hU : TwistCovariant ρ (adjoint θ a) χ U)
    {X : H →L[ℂ] H} (hX : IsInBicommutant ρ X) :
    summandCompression (selectedSpan (selectedParts I ρ hρ inc ν K GV c))
      (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap) = 0 := by
  let U₀ := U.trans (representationIsometry ρ hρ a⁻¹)
  have hU₀ : TwistCovariant ρ θ χ U₀ := remove_inner_twist hρ hU
  let S := selectedParts I ρ hρ inc ν K GV c
  let T := X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap
  have hle : selectedSpan S ≤ (selectedSpan S)ᗮ.comap T.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun P => ?_) ?_
    · obtain ⟨W, hW, he⟩ := P.property
      rw [← he]
      have ho : isotypicPart ρ hρ (twistImage U₀ W) ≤ (selectedSpan S)ᗮ := by
        unfold selectedSpan
        rw [Submodule.orthogonal_closure, ← Submodule.isOrtho_iff_le,
          Submodule.isOrtho_iSup_right]
        intro Q
        obtain ⟨Y, hY, heY⟩ := Q.property
        rw [← heY]
        have hirr := hU₀.irreducible_twistImage hW.1
        apply isotypicPart_isOrtho_of_ne hρ hirr hY.1
        intro heq
        have hsel := hY.of_mem_equivalentIrreducibles
          ((isotypicPart_eq_iff hρ hY.1 hirr).mp heq.symm)
        exact hn (invariant_of_selected_image hθK hθGV hχK htrans hU₀ hW hsel)
      intro x hx
      have hx₀ : U₀ x ∈ isotypicPart ρ hρ (twistImage U₀ W) := by
        rw [← hU₀.twistImage_isotypicPart hρ W]
        exact ⟨x, hx, rfl⟩
      have ha : ρ a (U₀ x) = U x := by
        change (ρ a * ρ a⁻¹) (U x) = U x
        rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      have hu := isotypicPart_invariant hρ _ a _ hx₀
      rw [ha] at hu
      exact ho (hX.mapsTo_isotypicPart hρ _ _ hu)
    · exact (Submodule.isClosed_orthogonal (selectedSpan S)).preimage T.continuous
  ext1 x
  change (selectedSpan S).orthogonalProjectionOnto (T x) = 0
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
  exact hle x.2

end Representation

/-- Both terms of the normalized distribution have support on invariant labels. -/
theorem invariantSupport : InvariantSupportStatement.{u,v,w} := by
  intro F _ _ G _ _ d hs L hL V hG A _ _ _ _ _ B K hK hθK hθGV hχK
    κ levi HP _ _ _ HQ _ _ _ P _ _ f hf
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  have htrans := outside_transversal L V hK hL.2.2
  have hvan : ∀ s : Label F G hs, ¬ IsInvariantLabel V B.θ B.ω s →
      (∀ p, (piDisc s L V B P hf p).main = 0 ∧ ∀ i, (piDisc s L V B P hf p).proper i = 0) ∧
      ∀ X, coefficient s L V B P hf X = 0 := by
    intro s hn
    have hop : ∀ p, (piDisc s L V B P hf p).main = 0 ∧
        ∀ i, (piDisc s L V B P hf p).proper i = 0 := by
      intro p
      constructor
      · exact compression_eq_zero_of_failure (I := 𝓘(ℝ, smoothModel F d))
          (inc := (ofInfinite F G).toMonoidHom) (ν := s.ν) (c := s.c)
          hθK hθGV hχK htrans hn B.norm_action B.covariance
          (SelectedTrace.action_bicommutant B.action B.norm_action Measure.haar B.orbit
            (B.test f p) (B.integrable_test hf p))
      · intro i
        exact compression_eq_zero_of_failure (I := 𝓘(ℝ, smoothModel F d))
          (inc := (ofInfinite F G).toMonoidHom) (ν := s.ν) (c := s.c)
          hθK hθGV hχK htrans hn (P.norm_ρP i.1) (P.twistCovariant_twistOp i)
          (SelectedTrace.action_bicommutant (P.ρP i.1) (P.norm_ρP i.1) Measure.haar
            (P.measurable i.1) (B.test f p) (B.integrable_test hf p))
    refine ⟨hop, fun X => ?_⟩
    have htr : ∀ p, Operators.trace s L V B P (piDisc s L V B P hf p) = 0 := by
      intro p
      simp only [Operators.trace, (hop p).1, (hop p).2, operatorTrace_zero, mul_zero,
        Finset.sum_const_zero, add_zero]
    simp [coefficient, htr]
  refine ⟨hvan, fun labels radius t => ?_⟩
  let C := fun s : Label F G hs => coefficient s L V B P hf 0
  let S := {s ∈ labels | radius s.ν = t}
  let S' := {s ∈ {s ∈ labels | IsInvariantLabel V B.θ B.ω s} | radius s.ν = t}
  change (∑' i : S, C i.val) = ∑' i : S', C i.val
  rw [tsum_subtype S C, tsum_subtype S' C]
  apply tsum_congr
  intro s
  by_cases h : s ∈ S
  · rw [Set.indicator_of_mem h]
    by_cases hi : IsInvariantLabel V B.θ B.ω s
    · exact (Set.indicator_of_mem (show s ∈ S' from ⟨⟨h.1, hi⟩, h.2⟩) C).symm
    · rw [Set.indicator_of_notMem (show s ∉ S' from fun e => hi e.1.2)]
      exact (hvan s hi).2 0
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (show s ∉ S' from fun e => h ⟨e.1.1, e.2⟩)]

end Langlands.Stabilization.Spectral
