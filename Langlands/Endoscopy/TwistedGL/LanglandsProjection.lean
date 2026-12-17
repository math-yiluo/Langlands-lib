import Langlands.Endoscopy.TwistedGL.ReorderingValue
import Langlands.Endoscopy.TwistedGL.StandardQuotient
import Langlands.Representation.Classification.ConstituentRelations
import Langlands.Representation.Unitary.Basic

/-! # The quotient from the globally ordered GL standard module -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining
  Classification

universe uF uV

/-- A specified nonzero quotient realizing the irreducible head and spanning
the space of intertwiners to that target. -/
def IsStandardProjection {G : Type uF} [Group G] {V W : Type uV}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {I : Representation ℂ G V} {τ : Representation ℂ G W} (q : I.IntertwiningMap τ) : Prop :=
  q ≠ 0 ∧ Function.Surjective q ∧ IsIrreducibleHead I τ ∧
    ∀ r : I.IntertwiningMap τ, ∃ a : ℂ, ∀ x, r x = a • q x

section Data

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S g))
  (v : ∀ g, Fin (S g).length → ℝ)

local notation "𝕋" => F.canonicalTopologicalData

/-- The GL input on the original Levi. Each factor is a unitarizable
irreducible quotient of the corresponding real twisted product. -/
def UnitaryRowQuotients (π : Blocks.{uF, max uF uV} 𝕋 B) : Prop :=
  letI := F.canonicalTopologicalData.topology
  ∀ g, IsIrreducibleQuotient
    (F.canonicalTopologicalData.twistedProductInduced (S g) (δ g) (v g)).representation
    (π g).representation ∧ IsUnitarizable (π g).representation

/-- The individual row reversals defining the first operator. -/
abbrev rowReversals : ∀ g, Equiv.Perm (Fin (S g).length) := fun _ => Fin.revPerm

/-- Parameters of the first ordering with the outer shift set to zero. -/
abbrev firstParameter : Fin (B.flatten S).length → ℂ :=
  flatParameter B S (shiftedInner B S v 0)

/-- The untwisted refined family in the first ordering. -/
abbrev firstBlocks : Blocks.{uF, max uF uV} 𝕋 (B.flatten S) :=
  Parabolic.flattenedSmoothFamily F 𝕋 B S δ

variable (Q : RowFamilies F B S δ (rowReversals B S))
  (r : Equiv.Perm (Fin (B.flatten S).length))

/-- The Levi representation in the realization by images of row reversals. -/
abbrev rowImages : Blocks.{uF, max uF uV} 𝕋 B :=
  localImage 𝕋 B S δ (rowReversals B S) v Q

set_option maxHeartbeats 1200000 in
/-- The composition of §3.3 from the global ordering through the row ordering
to the normalized induction of the row images. -/
def langlandsProjection
    (A : ReorderingMap F (B.flatten S) (firstBlocks F B S δ) (firstParameter B S v) r) :
    InducedMap 𝕋 (permutedShape (B.flatten S) r⁻¹)
      (permutedBlocks r⁻¹ (firstBlocks F B S δ))
      (permutedParameter r⁻¹ (firstParameter B S v)) (rowImages F B S δ v Q) 0 :=
  letI := F.canonicalTopologicalData.topology
  let q := rowQuotient.{uF, uV} F B S δ (rowReversals B S) v Q 0
  let f := Representation.IntertwiningMap.comp q A
  f

end Data

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- AGIKMS Lemma 3.3.1 for strict rows and a weakly decreasing global order,
given the unitarizable irreducible quotients on the original Levi. -/
def LanglandsProjectionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ}, 0 < N → ∀ (B : BlockShape N) (S : BlockRefinement B)
    (δ : ∀ g, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S g))
    (v : ∀ g, Fin (S g).length → ℝ) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B),
    TemperedRows F B S δ → (∀ g, StrictAnti (v g)) → UnitaryRowQuotients F B S δ v π →
    ∀ Q, RegularRows F B S δ (rowReversals B S) v ψ ν Q →
    letI := F.canonicalTopologicalData.topology
    let L := rowImages.{uF, uV} F B S δ v Q
    (∀ g, IsIrreducibleHead
      (F.canonicalTopologicalData.twistedProductInduced (S g) (δ g) (v g)).representation
      (L g).representation ∧ Nonempty (L g ≅ π g)) ∧
    Nonempty (induced F.canonicalTopologicalData B L 0 ≅
      (F.canonicalTopologicalData.normalizedProductInductionFunctor B).obj π) ∧
    ∀ r : Equiv.Perm (Fin (B.flatten S).length),
      Antitone (fun i => (firstParameter B S v (r i)).re) →
      ∀ A, IsReorderingValue.{uF, uV} F (B.flatten S) (firstBlocks F B S δ)
        (firstParameter B S v) r ψ ν A →
        IsStandardProjection (langlandsProjection.{uF, uV} F B S δ v Q r A)

end Langlands.Endoscopy.TwistedGL
