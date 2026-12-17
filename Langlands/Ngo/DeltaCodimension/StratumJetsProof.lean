import Langlands.Ngo.DeltaCodimension.StratumJets
import Langlands.Ngo.DeltaCodimension.CartanCoordinatesProof
import Langlands.Ngo.DeltaCodimension.RootStratumProof
import Langlands.Ngo.DeltaCodimension.StratumIndexProof
import Langlands.Algebra.RootValuation.CartanJetsProof
import Langlands.Algebra.RootValuation.TwistedBasisProof
import Langlands.Algebra.RootValuation.TwistedPolynomialProof
import Langlands.Algebra.AffineJet.Truncation
import Langlands.AlgebraicGeometry.CylinderImageProof
import Langlands.GroupScheme.Absolute.CentralizerProductClosedness
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Jacobson

/-! # Admissibility and codimension of the image of a root valuation stratum -/

set_option autoImplicit false
noncomputable section

open Topology
open Langlands.AlgebraicGeometry (schemeCodim)
open scoped ENat

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation AffineJet

/-- A constructible subset of jet space is determined by testing the
truncations of arcs over the algebraically closed ground field. -/
private lemma jet_subset {k J : Type*} [Field k] [IsAlgClosed k] [Finite J] {N : ℕ}
    {Z W : Set (space k J N)} (hZ : IsConstructible Z) (hW : IsConstructible W)
    (h : ∀ a, point (RingHom.id k) (truncate N a) ∈ Z →
      point (RingHom.id k) (truncate N a) ∈ W) : Z ⊆ W := by
  let : JacobsonSpace (space k J N) :=
    inferInstanceAs (JacobsonSpace (PrimeSpectrum (MvPolynomial (J × Fin N) k)))
  intro x hx
  by_contra hn
  obtain ⟨p, ⟨hp, hnp⟩, hc⟩ :=
    GroupScheme.CentralizerProduct.constructible_nonempty_inter_closedPoints
      (hZ.sdiff hW) ⟨x, hx, hn⟩
  let q : PrimeSpectrum (MvPolynomial (J × Fin N) k) := p
  obtain ⟨z, hz⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mp hc)
  have he : p = point (RingHom.id k) (truncate N (lift z)) := by
    rw [truncate_lift]
    apply PrimeSpectrum.ext
    change q.asIdeal = RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id k) z)
    rw [hz]
    exact Ideal.ext fun f => MvPolynomial.mem_vanishingIdeal_singleton_iff z f
  rw [he] at hp hnp
  exact hnp (h _ hp)

/-- At every level above twice the Jacobian order, all presentations give
the same constructible image with codimension equal to the linear cost
plus the Jacobian order. -/
theorem stratumJets : StratumJetsStatement := by
  intro k ι X Y _ _ _ _ _ _ _ _ _ P _ _ b hb F w ζ m hζ hne e W N hN Z
  obtain ⟨-, hm, hjac⟩ := stratumIndex_spec k ι X Y P b hb F w ζ m hζ hne
  obtain ⟨_, y, hy, -⟩ := hne
  have hbound (L : ℕ) (hL : e < L) (i : ι) : m i < orderOf w * L :=
    (hm i).trans_lt (Nat.mul_lt_mul_of_pos_left hL (orderOf_pos w))
  -- First work with an arbitrary presentation. Both levels see all the root orders.
  have himage (B : Basis (Fin (finrank ℤ X)) ℤ X)
      (E : TwistedBasis W ζ (orderOf w) (finrank ℤ X))
      (g : Fin (finrank ℤ X) → MvPolynomial (Fin (finrank ℤ X)) (PowerSeries k))
      (hg : E.IsTwist (cartanBasis k B) (F.polynomial B) g) :
      let U := jetMorphism N g '' E.sourceLocus N (rootForm k P) m
      Admissible N (rootStratum F w ζ m) ∧ IsConstructible U ∧ IsIrreducible U ∧
      (∀ a, a ∈ rootStratum F w ζ m ↔ point (RingHom.id k) (truncate N a) ∈ U) ∧
      schemeCodim U = ↑(linearCost (rootForm k P) W ζ m (orderOf w * N) + e) := by
    have hsource := cartanJets k _ ι W ζ _ _ E
    obtain ⟨⟨hadm, -⟩, -⟩ := hsource (N - e) (rootForm k P) m (by omega) (hbound _ (by omega))
    obtain ⟨hr, hd⟩ := hsource N (rootForm k P) m (by omega) (hbound _ (by omega))
    obtain ⟨hirr, hcod, -⟩ := hd ⟨y, hy⟩
    obtain ⟨heq, hfin⟩ := rootStratumImage k ι X Y P b hb F w ζ m B E g hg
    obtain ⟨ha, hc, hi, ht, hd'⟩ := cylinderImage k _ g _ N e _ hN hadm hr hirr
      (hjac B E g hg) hfin
    rw [heq]
    refine ⟨ha, hc, hi, ht, hd'.trans ?_⟩
    rw [hcod, Nat.cast_add]
  -- The common test on arcs gives equality on all scheme points.
  have heq (B : Basis (Fin (finrank ℤ X)) ℤ X)
      (E : TwistedBasis W ζ (orderOf w) (finrank ℤ X))
      (g : Fin (finrank ℤ X) → MvPolynomial (Fin (finrank ℤ X)) (PowerSeries k))
      (hg : E.IsTwist (cartanBasis k B) (F.polynomial B) g) :
      Z = jetMorphism N g '' E.sourceLocus N (rootForm k P) m := by
    obtain ⟨-, hc, -, ht, -⟩ := himage B E g hg
    apply Set.Subset.antisymm
    · rintro z ⟨B', E', g', hg', hz⟩
      obtain ⟨-, hc', -, ht', -⟩ := himage B' E' g' hg'
      exact jet_subset hc' hc (fun a h => (ht a).mp ((ht' a).mpr h)) hz
    · exact fun _ hz => ⟨B, E, g, hg, hz⟩
  -- Choose one presentation to transfer the properties of its image to the union.
  let B := finBasis ℤ X
  have hpow : W ^ orderOf w = 1 := by
    dsimp only [W]
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hrank : finrank k (Local.toralLie k X) = finrank ℤ X := by
    rw [finrank_eq_card_basis (cartanBasis k B), Fintype.card_fin]
  obtain ⟨E⟩ := TwistedBasis.nonempty (orderOf_pos w) hζ hpow hrank
  have hinv := (cartanCoordinates k ι X Y P b hb F B).1 w
  obtain ⟨g, hg⟩ := (twistedPolynomial k _ W ζ _ _ E (cartanBasis k B)
    (F.polynomial B) hinv).1.exists
  have hu := himage B E g hg
  dsimp only at hu
  rw [← heq B E g hg] at hu
  obtain ⟨ha, hc, hi, ht, hd⟩ := hu
  exact ⟨ha, hc, hi, ht, hd, heq⟩

end Langlands.Ngo.DeltaCodimension
