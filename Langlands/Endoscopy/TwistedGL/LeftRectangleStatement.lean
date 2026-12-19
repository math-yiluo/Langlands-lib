import Langlands.Endoscopy.TwistedGL.PinnedValueStatement
import Langlands.Endoscopy.TwistedGL.LanglandsProjection

/-! # The left rectangle of the twisted standard-module diagram -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric NormalizedIntertwining HarmonicAnalysis

universe u v z

section

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {K : Type z} [Field K]
    [Algebra K F.Carrier] {c : F.Carrier ≃ₐ[K] F.Carrier} {hc : c * c = 1}
    {hcont : letI := F.canonicalTopologicalData.topology; Continuous c}
    {n : ℕ} {B D : BlockShape n} {π : Blocks.{u,v} F.canonicalTopologicalData B}
    {τ : Blocks.{u,v} F.canonicalTopologicalData D} {s : Fin B.length → ℂ} {t : Fin D.length → ℂ}

/-- Conjugate a map by the two pointwise pullbacks. This transports the
embedding of an induced image into the full permuted induction. -/
def PinnedPullback.transport (P : PinnedPullback F c hc hcont B π s)
    (Q : PinnedPullback F c hc hcont D τ t) (A : InducedMap F.canonicalTopologicalData B π s τ t) :
    InducedMap F.canonicalTopologicalData B.reverse (thetaBlocks F c hc hcont B π)
      (thetaParameter s) (thetaBlocks F c hc hcont D τ) (thetaParameter t) :=
  let T := F.canonicalTopologicalData
  letI := T.topology
  let θ := (glTwist c n hc).toMonoidHom
  let J : Representation.IntertwiningMap ((induced T B π s).representation.comp θ)
      ((induced T D τ t).representation.comp θ) :=
    ⟨A.toLinearMap, fun g => A.isIntertwining' (θ g)⟩
  Q.equiv.toIntertwiningMap.comp (J.comp P.equiv.symm.toIntertwiningMap)

end

set_option maxHeartbeats 600000 in
/-- The left rectangle with its four explicit inducing lists. `j` embeds the
row images into the permuted induction and `q` corestricts to these images. -/
def LeftRectangle {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (B D : BlockShape n) (κ : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (π : Blocks.{u,max u v} F.canonicalTopologicalData D) (s : Fin D.length → ℂ)
    (r σ : Equiv.Perm (Fin D.length)) (A : ReorderingMap F D π s r)
    (q : InducedMap F.canonicalTopologicalData D π s κ 0)
    (j : InducedMap F.canonicalTopologicalData B κ 0 (permutedBlocks σ π)
      (permutedParameter (B := D) σ s)) : Prop :=
  let T := F.canonicalTopologicalData
  letI := T.topology
  let E := permutedShape D r⁻¹
  let τ := permutedBlocks r⁻¹ π
  let t := permutedParameter (B := D) r⁻¹ s
  let Z := permutedShape D σ
  ∀ (P₂ : PinnedPullback F c hc hcont E τ t) (P₁ : PinnedPullback F c hc hcont D π s)
    (P : PinnedPullback F c hc hcont B κ 0)
    (P₃ : PinnedPullback F c hc hcont Z (permutedBlocks σ π)
      (permutedParameter (B := D) σ s)),
    let jθ := PinnedPullback.transport.{u,max u v,z} P P₃ j
    let upper := fun Aθ : InducedMap T E.reverse (thetaBlocks F c hc hcont E τ)
        (thetaParameter t) (thetaBlocks F c hc hcont D π) (thetaParameter s) =>
      IsNormalizedTo.{u,v} F ψ ν (B := E.reverse) (thetaWeyl r) Aθ
    let lower := fun qθ : InducedMap T D.reverse (thetaBlocks F c hc hcont D π)
        (thetaParameter s) (thetaBlocks F c hc hcont B κ) (thetaParameter (0 : Fin B.length → ℂ)) =>
      IsNormalizedTo.{u,v} F ψ ν (B := D.reverse) (thetaWeyl σ)
        (Representation.IntertwiningMap.comp jθ qθ)
    (∃! Aθ, upper Aθ) ∧ (∃! qθ, lower qθ) ∧ Function.Injective jθ ∧
    ∀ Aθ, upper Aθ → ∀ qθ, lower qθ →
      Function.Surjective qθ ∧
      (∀ f : induced T E τ t, Aθ (P₂.equiv.toLinearEquiv f) = P₁.equiv.toLinearEquiv (A f)) ∧
      (∀ f : induced T D π s, qθ (P₁.equiv.toLinearEquiv f) = P.equiv.toLinearEquiv (q f)) ∧
      ∀ f : induced T E τ t, qθ (Aθ (P₂.equiv.toLinearEquiv f)) =
        P.equiv.toLinearEquiv (q (A f))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
/-- The two normalized arrows in the second column exist uniquely. Both
squares with pinned pullback commute, as does the rectangle for the actual
Langlands projection. The lower normalized value is taken into its image. -/
def LeftRectangleStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ g, Blocks.{u,max u v} F.canonicalTopologicalData (S g))
    (v₀ : ∀ g, Fin (S g).length → ℝ) (Q : RowFamilies F B S δ (rowReversals B S))
    (r : Equiv.Perm (Fin (B.flatten S).length)),
    letI := F.canonicalTopologicalData.topology
    (∀ x, ψ (c x) = ψ x) → TemperedRows F B S δ → (∀ g, Antitone (v₀ g)) →
    RegularRows F B S δ (rowReversals B S) v₀ ψ ν Q →
    ∀ (A : ReorderingMap.{u,v} F (B.flatten S)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
      (flatParameter B S (shiftedInner B S v₀ 0)) r),
    IsReorderingValue.{u,v} F (B.flatten S)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
      (flatParameter B S (shiftedInner B S v₀ 0)) r ψ ν A →
    LeftRectangle.{u,v,z} F c hc hcont ψ ν B (B.flatten S)
      (localImage.{u,max u v} F.canonicalTopologicalData B S δ (rowReversals B S) v₀ Q)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
      (flatParameter B S (shiftedInner B S v₀ 0)) r
      (blockDiagonalPermutation B S (rowReversals B S)) A
      (rowQuotient.{u,v} F B S δ (rowReversals B S) v₀ Q 0)
      (rowEmbedding.{u,v} F B S δ (rowReversals B S) v₀ Q 0)

end Langlands.Endoscopy.TwistedGL
