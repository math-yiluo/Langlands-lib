import Langlands.Endoscopy.CoTempered.AubertRestriction
import Langlands.Endoscopy.CoTempered.SwapLabels
import Langlands.Endoscopy.CoTempered.BlockParameter
import Langlands.Endoscopy.Classification.LocalBlockTwist

/-! # A compatible tempered presentation for the swapped Levi -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet
open Langlands.LocalFactor CommonClosure

universe u t v k i g r o l

/-- Compatibility of the chosen component identification with a permutation
of block classes, independent of how equal occurrences are enumerated. -/
def SwapComponent {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} (s : Equiv.Perm B.C.Block)
    (d : B.Swap x) : Prop :=
  ∀ j k, (B.P d.original).block k = s ((B.P x).block j) →
    d.quotient ((B.P x).family.gen j) = (B.P d.original).family.gen k

/-- Choose the component identification on a swapped parameter and transport
the whole presentation to the tempered side with commuting component maps. -/
def SwapPresentationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {c : Option (QuadraticWeilLift F E)}
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (C : BlockParameters B c) (_M : B.BlockModels C.rep)
    (s : Equiv.Perm B.C.Block), (∀ x, B.Presents x) → (∀ x, ExchangesAt B x s) →
    (∀ x : Key K, LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block x.G x.field_eq b).val z).val)) →
    (∀ (x : Key K) (φ : x.G.Param), x.G.Tempered φ → swapClass φ.val = x.ψ.val →
      ∃ d : B.Swap x, d.φ = φ ∧ SwapComponent s d) ∧
    ∀ {I : InfinitesimalData.{t,v,k,l} B.C} {x : Key K} (X : B.AubertRow I x)
      (P : B.Presentation x) (Y : B.AubertRow I P.residual),
      SwapComponent s X.swap → SwapComponent s Y.swap →
      ∃ (Q : B.Presentation X.swap.original) (ht : Q.t = P.t)
        (h : Q.residual = Y.swap.original),
        (∀ j, Q.gl j = s (P.gl (Fin.cast ht j))) ∧ Aligned X P Y Q h

end Langlands.Endoscopy.CoTempered
