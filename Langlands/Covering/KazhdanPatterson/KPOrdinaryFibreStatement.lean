import Langlands.Covering.KazhdanPatterson.KPSignedPacketMomentStatement
import Langlands.Covering.KazhdanPatterson.KPIsobaricBlockProduct

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Automorphic Langlands.Unramified RankTwoMoments

/-- Group the entire matching part of the ordinary discrete spectrum by its
isobaric datum, with no multiplicity restriction on the summands. -/
def KPOrdinaryFibreStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (V : Finset (FinitePlace K)),
  let W := {v // v ∉ V}
  ∀ (J : Type) (x : J → W → Pair) (y : W → Pair), (∀ w, Hermitian (y w)) →
    (∀ j, ∃ D : IsobaricData K, KPHasIsobaricParameters (V := V) D
      (fun w => Eigenvalues.ofTuple (x j w))) →
  let s := {j | ∀ w, RankTwoMoments.trace (x j w) = RankTwoMoments.trace (y w) ∧
    det (x j w) = det (y w)}
  let L := {D : IsobaricData K // ∃ j : s, KPHasIsobaricParameters (V := V) D
    (fun w => Eigenvalues.ofTuple (x j.val w))}
  let z : L ⊕ ↥(sᶜ : Set J) → W → Pair := Sum.elim (fun _ => y) (fun j => x j.val)
  KPCommonLinearSpectrum K L ∧ Subsingleton L ∧ (Nonempty L ↔ s.Nonempty) ∧
    ∀ (b : J → ℂ) (u : List (W × ℕ × ℤ) → ℂ), KPDiscreteWordSum x b u →
      let c : L ⊕ ↥(sᶜ : Set J) → ℂ := Sum.elim (fun _ => ∑' j : s, b j.val) (fun j => b j.val)
      KPDiscreteWordSum z c u ∧ KPDiscreteWordFibre z c y Sum.inl

end Langlands.KazhdanPatterson
