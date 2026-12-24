import Langlands.Endoscopy.GenericIntertwining.UnitaryStandardTorus
import Langlands.Endoscopy.GenericIntertwining.UnitaryCorootLabels
import Langlands.Endoscopy.GenericIntertwining.PadicSignedArtin

/-! # The signed diagonal of a unitary Asai block -/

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

/-- An indexed triangular diagonal carrying the torus value and the diagram sign. -/
def UnitaryBlocks.SignedDiagonal {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {r : ℕ} (L : Levi .linear r) (β : Weight r) (P : Pair.{u,v} F (baseExtension F))
    (η : base F →ₜ* ℂˣ) (w : base F) (t : Lattice r →+ Additive ℂˣ) : Prop :=
  ∃ mark : ↥(lines L β) → Bool, DiagramSigns L β mark ∧
    DiagonalOn (P.representation w) (lines L β)
      (fun j => ((t j.val).toMul : ℂ) * (SignedOrbit.character η (mark j) w : ℂ))

/-- Transport the tensor induction action to absolute root lines with the
quadratic character marking exchanged pairs and the odd fixed lines. -/
def UnitaryAsaiDiagonalStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (D : Extension F)
    (hd : Module.finrank F.Carrier D.field = 2) (s : base F) (hs : s ∉ sub F D)
    (e : ReciprocityFamily F) (w : base F), reciprocityUnits F e (baseExtension F) w = -1 →
  ∀ (η : base F →ₜ* ℂˣ), η ^ 2 = 1 → (∀ x, η x = 1 ↔ x ∈ sub F D) →
  ∀ (b : Family) {n : ℕ} (c : Cuts n)
    (X : Weight (size b n) → Σ d : ℕ, LRep .nonarchimedean (weilSubgroup F D) d)
    (t : Lattice (size b n) →+ Additive ℂˣ),
    StandardTorus F D (Unitary.level b c) X w⁻¹ s t →
  ∀ χ ∈ standardWeights (Unitary.level b c), ∀ β, AsaiLabels (Unitary.level b c) χ β →
  ∀ P : Pair.{u,v} F (baseExtension F),
    Nonempty (WeilDeligneRepresentation.Equiv P (artinFactorPair.{u,v} F (baseExtension F)
      (asaiL (size b (n - c.last)) hd s hs (X χ).2))) →
    SignedDiagonal (Unitary.level b c) β P η w t

end Langlands.Endoscopy.GenericIntertwining
