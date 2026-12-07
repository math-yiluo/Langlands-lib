import Langlands.Representation.NormalizedIntertwining.CocycleGammaRefinement
import Langlands.Representation.NormalizedIntertwining.CocycleGammaPairScalar

/-! # Coarse opposite compositions from a refined scalar relation -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData) {N : ℕ}
  (B : BlockShape N) (S : BlockRefinement B) (v : ∀ i, Fin (S i).length → ℝ)

/-- Let `b` be a regular function on parameters indexed by `κ`, and let `g` assign a
refined label to each index. The coarse parameters `s` at which `b` does not vanish at
`k ↦ (refined s)(g k)` form an open set. The set is dense once it is nonempty. -/
theorem isOpen_dense_regularEval_refinedParameter {κ : Type} [Fintype κ]
    (g : κ → Fin (B.flatten S).length) (b : RegularFunction T κ)
    (h : ∃ s, regularEval T b (fun k => refinedParameter B S v s (g k)) ≠ 0) :
    IsOpen {s | regularEval T b (fun k => refinedParameter B S v s (g k)) ≠ 0} ∧
      Dense {s | regularEval T b (fun k => refinedParameter B S v s (g k)) ≠ 0} := by
  let q := fun k => (B.flattenBlockEquiv S).symm (g k)
  let b' := regularFunctionAffinePullback T (fun k => (q k).1) (fun k => (v (q k).1 (q k).2 : ℂ)) b
  have he : ∀ s, regularEval T b' s =
      regularEval T b (fun k => refinedParameter B S v s (g k)) := fun s =>
    regularEval_affinePullback T _ _ b s
  have hset : {s | regularEval T b (fun k => refinedParameter B S v s (g k)) ≠ 0} =
      {s | regularEval T b' s ≠ 0} := by
    ext s
    simp only [Set.mem_ofPred_eq, he]
  rw [hset]
  obtain ⟨s, hs⟩ := h
  exact ⟨(isEntire_regularEval T b').isOpen_ne_zero,
    (isEntire_regularEval T b').dense_ne_zero ⟨s, by rw [he]; exact hs⟩⟩

/-- If `b • X = a • Y` with `a ≠ 0`, then `(b / a) • X = Y`. -/
theorem div_smul_eq_of_smul_eq {M : Type*} [AddCommGroup M] [Module ℂ M] {a b : ℂ} {X Y : M}
    (h : b • X = a • Y) (ha : a ≠ 0) : (b / a) • X = Y := by
  rw [div_eq_inv_mul, ← smul_smul, h, smul_smul, inv_mul_cancel₀ ha, one_smul]

variable (σ : Equiv.Perm (Fin B.length))

local notation "Bσ" => permutedShape B σ
local notation "Sσ" => permutedRefinement B S σ
local notation "τ" => refinedPermutation B S σ

variable {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

set_option maxHeartbeats 4000000 in
/-- **Coarse opposite compositions from a refined scalar relation.** Let `ρσ = 1`, and
let each coarse block `π_i` be the normalized induction of irreducible admissible
refined blocks `δ_{i,j}[v_{i,j}]`. Suppose that the refined operators for the
refinement of `σ` and the moved refinement of `ρ` satisfy
`b(x) · M(ρ_f, τδ, τx) ∘ M(τ, δ, x) = a(x) · id` at every refined parameter `x` where
both self-dual presentations are regular, and that `a` does not vanish identically on
the refined coarse parameters. Then on a dense open set of coarse parameters `s`,
`a(x) ≠ 0` for the refined parameter `x` of `s`, and
`(b(x) / a(x)) · M(ρ, σπ, σs) ∘ M(σ, π, s)` is the identity for every pair of self-dual
coarse presentations regular at `s` and `σs`. -/
theorem exists_dense_smul_comp_eq_of_refined
    (hM : UnnormalizedPresentationExistence.{uF, uV})
    (ρ : Equiv.Perm (Fin B.length)) (h : ρ * σ = 1)
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (δ : ∀ i, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S i))
    (e : letI := F.canonicalTopologicalData.topology
      ∀ i, π i ≅ F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (v i))
    (hπ : letI := F.canonicalTopologicalData.topology; ∀ i, (π i).IsAdmissible)
    (hδ : ∀ k, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible
          (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ k).representation ∧
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ k).IsAdmissible)
    (a b : RegularFunction F.canonicalTopologicalData (Fin (B.flatten S).length))
    (hall : ∀ (P : RationalFamily (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData
        B S δ) (permutedBlocks τ (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData
          B S δ)) id (permutedParameter τ))
      (Q : RationalFamily (permutedBlocks τ (Parabolic.flattenedSmoothFamily F
          F.canonicalTopologicalData B S δ))
        (permutedBlocks (B := permutedShape (B.flatten S) τ) (refinedOppositePermutation B S σ ρ)
          (permutedBlocks τ (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData
            B S δ))) id
        (permutedParameter (B := permutedShape (B.flatten S) τ)
          (refinedOppositePermutation B S σ ρ))),
      IsSelfDualUnnormalizedPresentation F ψ ν τ
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ) P →
      IsSelfDualUnnormalizedPresentation F ψ ν (B := permutedShape (B.flatten S) τ)
        (refinedOppositePermutation B S σ ρ)
        (permutedBlocks τ (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData
          B S δ)) Q →
      ∀ x, P.IsRegularAt x → Q.IsRegularAt (permutedParameter τ x) →
        regularEval F.canonicalTopologicalData b x •
            (Q.value (permutedParameter τ x)).comp (P.value x) =
          regularEval F.canonicalTopologicalData a x •
            inducedIdentity (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
              x (refinedOppositePermutation_mul B S σ ρ h))
    (ha : ∃ s, regularEval F.canonicalTopologicalData a (refinedParameter B S v s) ≠ 0) :
    ∃ U : Set (Fin B.length → ℂ), IsOpen U ∧ Dense U ∧ ∀ s ∈ U,
      regularEval F.canonicalTopologicalData a (refinedParameter B S v s) ≠ 0 ∧
      ∀ (M₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
        (M₂ : RationalFamily (permutedBlocks σ π)
          (permutedBlocks (B := permutedShape B σ) ρ (permutedBlocks σ π)) id
          (permutedParameter (B := permutedShape B σ) ρ)),
        IsSelfDualUnnormalizedPresentation F ψ ν σ π M₁ →
        IsSelfDualUnnormalizedPresentation F ψ ν (B := permutedShape B σ) ρ
          (permutedBlocks σ π) M₂ →
        M₁.IsRegularAt s → M₂.IsRegularAt (permutedParameter σ s) →
        (regularEval F.canonicalTopologicalData b (refinedParameter B S v s) /
            regularEval F.canonicalTopologicalData a (refinedParameter B S v s)) •
          (M₂.value (permutedParameter σ s)).comp (M₁.value s) = inducedIdentity π s h := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := isTopologicalRing T
  let := T.secondCountableTopology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let := ν.val.isAddHaar
  have h' := refinedOppositePermutation_mul B S σ ρ h
  obtain ⟨P₁, hP₁⟩ := hM p F ψ ν _ (B.flatten S)
    (Parabolic.flattenedSmoothFamily F T B S δ) hδ τ
  obtain ⟨Q, hQ⟩ := hM p F ψ ν _ (permutedShape (B.flatten S) τ)
    (permutedBlocks τ (Parabolic.flattenedSmoothFamily F T B S δ)) (fun k => hδ (τ⁻¹ k))
    (refinedOppositePermutation B S σ ρ)
  -- A coarse parameter at which `Q` is regular after refinement and permutation.
  obtain ⟨P₂, hP₂, htr⟩ := exists_unnormalizedPresentation_shapeCast T
    (permutedShape_flatten B S σ) (refinedFlatten_family_eq T B S σ δ)
    (σ₁ := refinedPermutation Bσ Sσ ρ) (σ₂ := refinedOppositePermutation B S σ ρ) rfl
    ν.val.measure Q hQ
  obtain ⟨s', hs'⟩ := exists_regular_refinedParameter_of_unnormalized T Bσ Sσ ρ
    (fun i => δ (σ⁻¹ i)) (fun i => v (σ⁻¹ i)) P₂ hP₂
  let s₀ : Fin B.length → ℂ := fun i => s' (σ i)
  have hs₀ : permutedParameter σ s₀ = s' :=
    funext fun i => congrArg s' (σ.apply_symm_apply i)
  have hQ₀ : Q.IsRegularAt (permutedParameter τ (refinedParameter B S v s₀)) := by
    refine ((htr _ _ (refinedFlatten_parameter_eq B S σ v s₀)).1).mp ?_
    rw [hs₀]
    exact hs'
  -- The three dense open conditions.
  have hU₁ := isOpen_dense_regularEval_refinedParameter T B S v id P₁.den
    (exists_regular_refinedParameter_of_unnormalized T B S σ δ v P₁ hP₁)
  have hU₂ := isOpen_dense_regularEval_refinedParameter T B S v (fun k => τ⁻¹ k) Q.den
    ⟨s₀, hQ₀⟩
  have hU₃ := isOpen_dense_regularEval_refinedParameter T B S v id a ha
  refine ⟨_, (isOpen_dense_inter hU₁ (isOpen_dense_inter hU₂ hU₃)).1,
    (isOpen_dense_inter hU₁ (isOpen_dense_inter hU₂ hU₃)).2, ?_⟩
  rintro s ⟨hs₁, hs₂, hs₃⟩
  refine ⟨hs₃, fun M₁ M₂ hM₁ hM₂ hm₁ hm₂ => ?_⟩
  have hp₁ : P₁.IsRegularAt (refinedParameter B S v s) := hs₁
  have hq : Q.IsRegularAt (permutedParameter τ (refinedParameter B S v s)) := hs₂
  have hx := hall P₁ Q hP₁ hQ (refinedParameter B S v s) hp₁ hq
  have hc := div_smul_eq_of_smul_eq hx hs₃
  have hfine := fun y k => smul_compactRestriction_comp_of_eq_inducedIdentity T h'
    (refinedParameter B S v s) (P₁.value (refinedParameter B S v s))
    (Q.value (permutedParameter τ (refinedParameter B S v s))) hc y k
  have hmain := smul_comp_eq_inducedIdentity_of_refined T B S σ π δ v ρ e h M₁ M₂ P₁ Q hM₁ hM₂
    hP₁ hQ s _ hm₁ hm₂ hp₁ hq hfine
  exact hmain hπ

end Langlands.NormalizedIntertwining
