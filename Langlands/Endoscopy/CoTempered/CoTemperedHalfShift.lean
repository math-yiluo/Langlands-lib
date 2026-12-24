import Langlands.Endoscopy.CoTempered.MixedOperators
import Langlands.Representation.NormalizedIntertwining.HolomorphyFromRankOne

/-! # Exchanging two co-tempered rows at distance one half -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NormalizedIntertwining

universe u t l

/-- For two rows attached to swaps of tempered families, the normalized exchange is
holomorphic in either order when the first row has exponent `±1/2` and the other has
exponent zero. This is the co-tempered row case of the unlinked-block calculation in
AGIKMS, proof of Proposition 4.5.2, using Mœglin–Waldspurger I.6.3 (ii). -/
def CoTemperedHalfShiftStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
    (ψW : AdditiveCharacter F E)
    (ν : Langlands.LocalFactor.PadicAbelian.SelfDualHaar (fieldData F E) ψW)
    (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ {m n : ℕ} {d : Fin m → ℕ} {e : Fin n → ℕ}
      (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i))
      (Y : ∀ j, ARep nonarchimedean (weilSubgroup F E) (e j)),
      (∀ i, 0 < d i) → (∀ j, 0 < e j) →
      (∀ i, TemperedA (X i)) → (∀ j, TemperedA (Y j)) →
    ∀ (P : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun i => swapRep (X i)))
      (Q : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (Y j)))
      (x : ℂ), x = -(1 / 2) ∨ x = 1 / 2 →
      IsNormalizedHolomorphicAt.{u,l} (E.asPadicField (p := p)) ψW ν (Equiv.swap 0 1)
        (rankOneBlocks (T := fieldData F E) P.pos Q.pos P.rep Q.rep) ![x, 0] ∧
      IsNormalizedHolomorphicAt.{u,l} (E.asPadicField (p := p)) ψW ν (Equiv.swap 0 1)
        (rankOneBlocks (T := fieldData F E) Q.pos P.pos Q.rep P.rep) ![0, x]

end Langlands.Endoscopy.CoTempered
