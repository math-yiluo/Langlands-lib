import Langlands.Endoscopy.GenericIntertwining.UnitaryAsaiDiagonal

/-! # The signed diagonal of a mixed unitary block -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned ArthurNormalization Parameter ArtinBlocks
open ClassicalReflection.Tower UnitaryBlocks
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open SplitBC (Family size)
open EvenOrthogonal (Cuts)
open scoped Classical

universe u v

/-- Transport the actual induced mixed factor to the two copies of the
absolute rectangle, with one quadratic mark per exchanged pair. -/
def UnitaryMixedDiagonalStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (D : Extension F)
    (_hd : Module.finrank F.Carrier D.field = 2) (s : base F) (_hs : s ∉ sub F D)
    (e : ReciprocityFamily F) (w : base F), reciprocityUnits F e (baseExtension F) w = -1 →
  ∀ (η : base F →ₜ* ℂˣ), η ^ 2 = 1 → (∀ x, η x = 1 ↔ x ∈ sub F D) →
  ∀ (b : Family) {n : ℕ} (c : Cuts n)
    (X : Weight (size b n) → Σ d : ℕ, LRep .nonarchimedean (weilSubgroup F D) d)
    (t : Lattice (size b n) →+ Additive ℂˣ),
    StandardTorus F D (Unitary.level b c) X w⁻¹ s t →
  ∀ χ ∈ standardWeights (Unitary.level b c), ∀ χ' ∈ standardWeights (Unitary.level b c),
  ∀ β, InducedLabels (Unitary.level b c) χ χ' β →
  ∀ P : Pair.{u,v} F (baseExtension F),
    Nonempty (WeilDeligneRepresentation.Equiv P (inducedPair F (baseExtension F) D bot_le
      (artinFactorPair.{u,v} F D (ClassicalReflection.mixedL (X χ).2 (X χ').2)))) →
    SignedDiagonal (Unitary.level b c) β P η w t

end Langlands.Endoscopy.GenericIntertwining
