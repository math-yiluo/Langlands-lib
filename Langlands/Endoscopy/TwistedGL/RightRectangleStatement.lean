import Langlands.Endoscopy.TwistedGL.LanglandsProjection

/-! # Naturality and descent in the right rectangle for twisted GL -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric NormalizedIntertwining HarmonicAnalysis

universe u v

section

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
    {n : ℕ} (D : BlockShape n) (π' π : Blocks.{u,v} T D)

/-- A choice of representation equivalence on each block. -/
abbrev BlockEquivalences :=
  ∀ i, letI := T.topology; Representation.Equiv (π' i).representation (π i).representation

/-- The product of the given block maps, twisted by the prescribed parameters
and then induced. -/
def induceBlocks (e : BlockEquivalences T D π' π) (s : Fin D.length → ℂ) :
    InducedMap T D π' s π s :=
  letI := T.topology
  inducedBlockMap (T := T) (B := D) (π := π') (π' := π) (fun i => (e i).toIntertwiningMap) s

/-- The same block maps in the order specified by `r`. -/
def reorderedEquivalences (e : BlockEquivalences T D π' π) (r : Equiv.Perm (Fin D.length)) :
    BlockEquivalences T (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π) :=
  fun i => e ((r⁻¹)⁻¹ i)

end

section

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (δ' δ : ∀ g, Blocks.{u,max u v} F.canonicalTopologicalData (S g))
    (v₀ : ∀ g, Fin (S g).length → ℝ)
    (Q' : RowFamilies F B S δ' (rowReversals B S))
    (Q : RowFamilies F B S δ (rowReversals B S))
    (e : ∀ g, BlockEquivalences F.canonicalTopologicalData (S g) (δ' g) (δ g))

local notation "𝕋" => F.canonicalTopologicalData

/-- Place the row maps in the first order. -/
def firstEquivalences : BlockEquivalences 𝕋 (B.flatten S)
    (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ')
    (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ) :=
  fun i => e ((B.flattenBlockEquiv S).symm i).1 ((B.flattenBlockEquiv S).symm i).2

/-- The map on each image is specified by the corresponding row quotient.
`yEquiv` identifies the real and complex induction models of that row. -/
def DescendsOnRows (b : BlockEquivalences 𝕋 B
    (localImage.{u,max u v} F.canonicalTopologicalData B S δ' (rowReversals B S) v₀ Q')
    (localImage.{u,max u v} F.canonicalTopologicalData B S δ (rowReversals B S) v₀ Q)) : Prop :=
  letI := F.canonicalTopologicalData.topology
  ∀ g,
    let t := fun i => (v₀ g i : ℂ)
    let q' := blockImageQuot 𝕋 (S g) (δ' g) Fin.revPerm (v₀ g) (Q' g)
    let q := blockImageQuot 𝕋 (S g) (δ g) Fin.revPerm (v₀ g) (Q g)
    ∀ f : induced 𝕋 (S g) (δ' g) t,
      (b g).toLinearEquiv (q' ((yEquiv 𝕋 (S g) (δ' g) (v₀ g)).symm.toLinearEquiv f)) =
        q ((yEquiv 𝕋 (S g) (δ g) (v₀ g)).symm.toLinearEquiv
          (induceBlocks 𝕋 (S g) (δ' g) (δ g) (e g) t f))

end

/-- Naturality of reordering, of the quotient and of their composite under
induction of one fixed family of block maps and its descent. -/
def RightRectangle {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {n : ℕ} (B D : BlockShape n) (κ' κ : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (π' π : Blocks.{u,max u v} F.canonicalTopologicalData D) (s : Fin D.length → ℂ)
    (r : Equiv.Perm (Fin D.length))
    (A' : ReorderingMap F D π' s r) (A : ReorderingMap F D π s r)
    (q' : InducedMap F.canonicalTopologicalData D π' s κ' 0)
    (q : InducedMap F.canonicalTopologicalData D π s κ 0)
    (e : BlockEquivalences F.canonicalTopologicalData D π' π)
    (b : BlockEquivalences F.canonicalTopologicalData B κ' κ) : Prop :=
  let T := F.canonicalTopologicalData
  letI := T.topology
  let E := permutedShape D r⁻¹
  let t := permutedParameter (B := D) r⁻¹ s
  let Φ₂ := induceBlocks T E (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π)
    (reorderedEquivalences T D π' π e r) t
  let Φ₁ := induceBlocks T D π' π e s
  let Φ := induceBlocks T B κ' κ b 0
  Function.Bijective Φ₂ ∧ Function.Bijective Φ₁ ∧ Function.Bijective Φ ∧
    (∀ f, A (Φ₂ f) = Φ₁ (A' f)) ∧ (∀ f, q (Φ₁ f) = Φ (q' f)) ∧
    ∀ f, q (A (Φ₂ f)) = Φ (q' (A' f))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
/-- The common block equivalences descend uniquely on the rows, and the
induced maps make both squares of the right rectangle commute. -/
def RightRectangleStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (δ' δ : ∀ g, Blocks.{u,max u v} F.canonicalTopologicalData (S g))
    (v₀ : ∀ g, Fin (S g).length → ℝ)
    (Q' : RowFamilies F B S δ' (rowReversals B S))
    (Q : RowFamilies F B S δ (rowReversals B S))
    (e : ∀ g, BlockEquivalences F.canonicalTopologicalData (S g) (δ' g) (δ g))
    (r : Equiv.Perm (Fin (B.flatten S).length)),
    TemperedRows F B S δ' → TemperedRows F B S δ → (∀ g, Antitone (v₀ g)) →
    RegularRows F B S δ' (rowReversals B S) v₀ ψ ν Q' →
    RegularRows F B S δ (rowReversals B S) v₀ ψ ν Q →
    (∃! b, DescendsOnRows.{u,v} F B S δ' δ v₀ Q' Q e b) ∧
    ∀ b, DescendsOnRows.{u,v} F B S δ' δ v₀ Q' Q e b →
    ∀ A, IsReorderingValue.{u,v} F (B.flatten S)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
      (flatParameter B S (shiftedInner B S v₀ 0)) r ψ ν A →
      (∃! A', IsReorderingValue.{u,v} F (B.flatten S)
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ')
        (flatParameter B S (shiftedInner B S v₀ 0)) r ψ ν A') ∧
      ∀ A', IsReorderingValue.{u,v} F (B.flatten S)
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ')
        (flatParameter B S (shiftedInner B S v₀ 0)) r ψ ν A' →
      RightRectangle.{u,v} F B (B.flatten S)
        (localImage.{u,max u v} F.canonicalTopologicalData B S δ' (rowReversals B S) v₀ Q')
        (localImage.{u,max u v} F.canonicalTopologicalData B S δ (rowReversals B S) v₀ Q)
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ')
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
        (flatParameter B S (shiftedInner B S v₀ 0)) r A' A
        (rowQuotient.{u,v} F B S δ' (rowReversals B S) v₀ Q' 0)
        (rowQuotient.{u,v} F B S δ (rowReversals B S) v₀ Q 0)
        (firstEquivalences.{u,v} F B S δ' δ e) b

end Langlands.Endoscopy.TwistedGL
