import Langlands.Endoscopy.CoTempered.MixedNormalized
import Langlands.Endoscopy.CoTempered.MixedInclusion

/-! # Signed extensions on the two ordered block models -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open TwistedAubert TwistedAubert.GLComplex Langlands.Classification.SpehPair
universe u t l
set_option maxHeartbeats 1800000

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- The ordered pair of twists in the isolated dual induction. -/
abbrev halfPair {e b : ℕ} (he : 0 < e) (h₀ : e + e = b)
    (B : MixedSign.Space.{u, max u l} F E e) :=
  pairModel he he h₀ B B (-(1 / 2)) (1 / 2)

/-- The map induced by the identity and an embedding is injective. -/
theorem pairMap_injective {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (P : MixedSign.Space.{u, max u l} F E a) {Q Q' : MixedSign.Space.{u, max u l} F E b}
    (f : letI := (fieldData F E).topology; Q.representation.IntertwiningMap Q'.representation)
    (hf : Function.Injective f) : Function.Injective (pairMap ha hb h P f) := by
  let := (fieldData F E).topology
  unfold pairMap
  apply NormalizedIntertwining.inducedBlockMap_injective
  intro i
  change Fin 2 at i
  fin_cases i
  · exact Function.injective_id
  · exact hf

variable {n : ℕ} {d : Fin n → ℕ}
    (lift : Option (QuadraticWeilLift F E))
    (R : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j))
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
    {ψW : AdditiveCharacter F E}
    {c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))}
    {S T : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    (sub : ArthurRow.{u,t,l} σ hσ ψW c S) (tgt : ArthurRow.{u,t,l} σ hσ ψW c T)
    {X Y Z : GLComplex.{u,l} (fieldData F E) (∑ j, d j)}
    (s : Sequence X Y Z) {M : (fieldData F E).Multisegment.{max u l,u}}
    (hY : IsStandardQuotient M Y.A) {k : ℕ} {β : ℂ}

include s hY in
/-- Obtain the signed extension on the isolated pair of opposite half twists. -/
theorem signedSingle {e : ℕ} (he : 0 < e) (h₀ : e + e = ∑ j, d j)
    (B : MixedSign.Space.{u, max u l} F E e)
    (y : DualPair.{u,l} (fieldData F E) Y.A (halfPair he h₀ B) (supportDegree M) k) :
    letI := (fieldData F E).topology
    Y.θ.toMulEquiv = glTwist σ (∑ j, d j) hσ → X.A.IsIrreducible → Z.A.IsIrreducible →
    X.TerminalComparison sub.rep.representation sub.action (MixedCross.sign lift R) →
    Z.TerminalComparison tgt.rep.representation tgt.action β →
    ∃ ext : MixedTransition.Extension sub.rep.representation (halfPair he h₀ B).representation
      tgt.rep.representation,
      Nonempty (Signed ext (glTwist σ (∑ j, d j) hσ) (MixedCross.sign lift R) β
        sub.action tgt.action) := by
  let := (fieldData F E).topology
  intro hp hX hZ ex ez
  exact s.signedDual (U := sub.rep) (W := tgt.rep) σ hσ sub.pos hY y hp hX hZ
    sub.irreducible tgt.irreducible sub.action tgt.action sub.twists tgt.twists _ _ ex ez

include s hY in
/-- Adjoin the other blocks. The inclusion is induced by the given isolated
embedding after identification of its source. -/
theorem signedFamily {a b e : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = ∑ j, d j)
    (he : 0 < e) (h₀ : e + e = b) (P : MixedSign.Space.{u, max u l} F E a)
    (Q : MixedSign.Space.{u, max u l} F E b) (B : MixedSign.Space.{u, max u l} F E e)
    (y : DualPair.{u,l} (fieldData F E) Y.A (pairModel ha hb h P (halfPair he h₀ B) 0 0)
      (supportDegree M) k)
    (x : DualAt.{u,l} (fieldData F E) X.A (pairModel ha hb h P Q 0 0) (supportDegree M)) :
    letI := (fieldData F E).topology
    Y.θ.toMulEquiv = glTwist σ (∑ j, d j) hσ → X.A.IsIrreducible → Z.A.IsIrreducible →
    ∀ j₀ : Q.representation.IntertwiningMap (halfPair he h₀ B).representation,
      Function.Injective j₀ →
    X.TerminalComparison sub.rep.representation sub.action (MixedCross.sign lift R) →
    Z.TerminalComparison tgt.rep.representation tgt.action β →
    ∃ (ext : MixedTransition.Extension sub.rep.representation
          (pairModel ha hb h P (halfPair he h₀ B) 0 0).representation tgt.rep.representation)
      (ι : sub.rep.representation.Equiv (pairModel ha hb h P Q 0 0).representation),
      (∀ x, ext.j x = pairMap ha hb h P j₀ (ι x)) ∧
        Nonempty (Signed ext (glTwist σ (∑ j, d j) hσ) (MixedCross.sign lift R) β
          sub.action tgt.action) := by
  let := (fieldData F E).topology
  intro hp hX hZ j₀ hj ex ez
  exact s.signedWithInclusion (U := sub.rep) (W := tgt.rep) σ hσ sub.pos hY y x hp hX hZ
    sub.irreducible tgt.irreducible (pairMap ha hb h P j₀) (pairMap_injective ha hb h P j₀ hj)
    sub.action tgt.action sub.twists tgt.twists _ _ ex ez

end Langlands.Endoscopy.CoTempered.MixedOperators
