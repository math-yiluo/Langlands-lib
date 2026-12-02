import Langlands.Representation.Archimedean.SmoothInvariantBanachSubspace

/-! # Factoring a smooth map through its kernel and image closure -/

noncomputable section

open Set Topology
open scoped ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.DerivativeSmoothVectors

universe uA uE uF

variable {A : Type uA} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  (R : Aˣ →* (E →L[ℂ] E)) (S : Aˣ →* (F →L[ℂ] F))

local notation "I" => 𝓘(ℝ, A)
local notation:max "D" R:max => DerivativeSmoothVectors I R

/-- An equivariant smooth map factors through the smooth carriers of the Banach
kernel quotient and image closure. The middle map is injective with dense image.
Its surjectivity is equivalent to the closedness of the original image. -/
def SmoothRangeFactorizationStatement : Prop :=
  have := ‹FiniteDimensional ℝ A›;
  have := ‹CompleteSpace E›;
  have := ‹CompleteSpace F›;
  IsContinuousRepresentation R → IsContinuousRepresentation S →
    ∀ (T : D R →L[ℂ] D S),
      (∀ g v, T (representation I R g v) = representation I S g (T v)) →
      ∃ (R₀ : Aˣ →* ((E ⧸ smoothNormClosure R T.toLinearMap.ker) →L[ℂ]
            (E ⧸ smoothNormClosure R T.toLinearMap.ker)))
        (S₀ : Aˣ →* (smoothNormClosure S T.toLinearMap.range.topologicalClosure →L[ℂ]
          smoothNormClosure S T.toLinearMap.range.topologicalClosure)),
        IsContinuousRepresentation R₀ ∧ IsContinuousRepresentation S₀ ∧
        ∃ (Q : D R →L[ℂ] D R₀) (J : D S₀ →L[ℂ] D S) (B : D R₀ →L[ℂ] D S₀),
          Function.Surjective Q ∧ IsOpenMap Q ∧ IsClosedEmbedding J ∧
          Q.toLinearMap.ker = T.toLinearMap.ker ∧
          J.toLinearMap.range = T.toLinearMap.range.topologicalClosure ∧
          (∀ g v, Q (representation I R g v) = representation I R₀ g (Q v)) ∧
          (∀ g v, J (representation I S₀ g v) = representation I S g (J v)) ∧
          (∀ g v, B (representation I R₀ g v) = representation I S₀ g (B v)) ∧
          (∀ v, J (B (Q v)) = T v) ∧ Function.Injective B ∧ DenseRange B ∧
          (IsClosed (Set.range T) ↔ Function.Surjective B)

set_option maxHeartbeats 650000 in
theorem smoothRangeFactorization : SmoothRangeFactorizationStatement R S := by
  intro hR hS T hT
  let W := T.toLinearMap.ker
  let Z := T.toLinearMap.range.topologicalClosure
  have hZc : IsClosed (Z : Set (D S)) := Submodule.isClosed_topologicalClosure _
  have hW (g : Aˣ) (v : D R) (hv : v ∈ W) : representation I R g v ∈ W := by
    change T (representation I R g v) = 0
    rw [hT, show T v = 0 from hv, map_zero]
  have hZ (g : Aˣ) (v : D S) (hv : v ∈ Z) : representation I S g v ∈ Z := by
    apply closure_minimal (t := (representation I S g) ⁻¹' (Z : Set (D S))) _
      (hZc.preimage ?_) hv
    · rintro _ ⟨u, rfl⟩
      exact Submodule.le_topologicalClosure _ ⟨representation I R g u, hT g u⟩
    · exact (continuous_representation_units S hS).comp (continuous_const.prodMk continuous_id)
  let R₀ := banachQuotientRepresentation R (smoothNormClosure R W) (smoothNormClosure_invariant R W hW)
  let S₀ := banachRestriction S (smoothNormClosure S Z) (smoothNormClosure_invariant S Z hZ)
  obtain ⟨hR₀, Q, hQs, hQo, hQker, hQG, _⟩ := smoothInvariantQuotient R hR W T.isClosed_ker hW
  obtain ⟨hS₀, J, hJc, hJrange, hJG, _⟩ :=
    smoothInvariantBanachSubspace S hS Z hZc hZ
  let e := LinearEquiv.ofInjective J.toLinearMap hJc.injective
  let T₀ : D R →ₗ[ℂ] D S₀ := e.symm.toLinearMap.comp
    (T.toLinearMap.codRestrict J.toLinearMap.range fun v =>
      hJrange.symm ▸ Submodule.le_topologicalClosure _ ⟨v, rfl⟩)
  have hT₀ (v : D R) : J (T₀ v) = T v :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have hT₀c : Continuous T₀ := hJc.isEmbedding.continuous_iff.mpr
    ((show (J : D S₀ → D S) ∘ T₀ = T from funext hT₀).symm ▸ T.continuous)
  have hKer : Q.toLinearMap.ker ≤ T₀.ker := by
    intro v hv
    have hv' : v ∈ W := hQker ▸ hv
    change T v = 0 at hv'
    apply LinearMap.mem_ker.mpr
    apply hJc.injective
    rw [hT₀, hv', map_zero]
  let q := Q.toLinearMap.quotKerEquivOfSurjective hQs
  let B₀ := (Q.toLinearMap.ker.liftQ T₀ hKer).comp q.symm.toLinearMap
  have hB₀ (v : D R) : B₀ (Q v) = T₀ v := by
    have he : q.symm (Q v) = Submodule.Quotient.mk v := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change Q.toLinearMap.ker.liftQ T₀ hKer (q.symm (Q v)) = _
    rw [he, Submodule.liftQ_apply]
  let B : D R₀ →L[ℂ] D S₀ :=
    ⟨B₀, (hQo.isQuotientMap Q.continuous hQs).continuous_iff.mpr
      ((show (B₀ : D R₀ → D S₀) ∘ Q = T₀ from funext hB₀).symm ▸ hT₀c)⟩
  have hB (v : D R) : J (B (Q v)) = T v :=
    (congrArg J (hB₀ v)).trans (hT₀ v)
  have hBi : Function.Injective B := by
    intro v w h
    obtain ⟨a, rfl⟩ := hQs v
    obtain ⟨b, rfl⟩ := hQs w
    have ht := congrArg J h
    rw [hB, hB] at ht
    have hz : a - b ∈ LinearMap.ker T.toLinearMap := by
      change T (a - b) = 0
      rw [map_sub, ht, sub_self]
    have hz' : a - b ∈ Q.toLinearMap.ker := hQker.symm ▸ hz
    change Q (a - b) = 0 at hz'
    rwa [map_sub, sub_eq_zero] at hz'
  have hBr : J '' Set.range B = Set.range T := by
    ext v
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      obtain ⟨y, rfl⟩ := hQs w
      exact ⟨y, (hB y).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨B (Q y), ⟨Q y, rfl⟩, hB y⟩
  have hJz (v : D S₀) : J v ∈ closure (Set.range T) := by
    have he := congrArg (fun U : Submodule ℂ (D S) => J v ∈ U) hJrange
    exact he.mp (J.toLinearMap.mem_range_self v)
  have hBd : DenseRange B := by
    intro v
    have hj := hJz v
    rw [← hBr, hJc.closure_image_eq] at hj
    obtain ⟨w, hw, he⟩ := hj
    exact hJc.injective he ▸ hw
  have hBG (g : Aˣ) (v : D R₀) :
      B (representation I R₀ g v) = representation I S₀ g (B v) := by
    obtain ⟨x, rfl⟩ := hQs v
    apply hJc.injective
    rw [← hQG, hJG, hB, hB, hT]
  refine ⟨R₀, S₀, hR₀, hS₀, Q, J, B, hQs, hQo, hJc, hQker, hJrange,
    hQG, hJG, hBG, hB, hBi, hBd, ?_⟩
  constructor
  · intro hc v
    have hv := hJz v
    rw [hc.closure_eq, ← hBr] at hv
    obtain ⟨_, ⟨w, rfl⟩, he⟩ := hv
    exact ⟨w, hJc.injective he⟩
  · intro hs
    rw [← hBr, hs.range_eq, image_univ]
    exact hJc.isClosed_range

end Langlands.Archimedean.DerivativeSmoothVectors
