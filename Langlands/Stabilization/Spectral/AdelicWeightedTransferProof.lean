import Langlands.Stabilization.Spectral.AdelicWeightedTransfer
import Langlands.Stabilization.Spectral.AdelicTransferBoundsProof

/-! # Summing weighted characters over matching source pairs -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram r : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} D K ram I} {V : Finset (FinitePlace F)}

local notation "Inf" => CanonicalInfinitesimalCharacter F G D.smooth

theorem LeviEvaluation.eval_apply (L : LeviEvaluation S V) (a : I → ℂ) :
    L.eval a = ∑ i ∈ L.active,
      GlobalWeightedCharacter.value L.measures L.r (L.localValue i) * a i := by
  simp [LeviEvaluation.eval, LinearMap.sum_apply]

namespace DiscreteSource

variable [IsAffineHom G.X.hom] (P : DiscreteSource.{v,w,v',w'} (S.atRam r))
  {N : AdelicSpectralNorms D}

set_option maxHeartbeats 1400000 in
/-- On a fixed evaluation the source pairs are controlled by the projection of
one finite incidence set, simultaneously for all the active coordinates. -/
theorem weighted_sum (h : P.Inputs N) (hV : ram ∪ r ⊆ V) (ν : Inf) (c : K.Character V)
    (L : LeviEvaluation S V) (e : P.Pair V → ℂ)
    (he : ∀ p, P.MapsTo ν c p → e p = L.eval (P.rows.coeff V p.1 p.2)) :
    (Function.support (P.restrictValues ν c e)).Finite ∧
    HasSum (P.restrictValues ν c e) (L.eval (P.transferredPart V ν c)) := by
  let A := Prod.fst '' P.rows.incidence V ν
    {i | (S.rep i).TraceOnTypes (K.displayed D V).subtype L.types}
  have hA : A.Finite := (h.bounds.finite_incidence h.induction.1 hV ν L.types).image Prod.fst
  let w (i : I) := GlobalWeightedCharacter.value L.measures L.r (L.localValue i)
  let a (i : I) (p : P.Pair V) := if P.MapsTo ν c p then P.rows.coeff V p.1 p.2 i else 0
  have ha (i : I) (hi : i ∈ L.active) : Function.support (a i) ⊆ A := by
    intro p hp
    change a i p ≠ 0 at hp
    by_cases hm : P.MapsTo ν c p
    · have hn : P.rows.coeff V p.1 p.2 i ≠ 0 := by simpa only [a, ite_eq_left hm] using hp
      have hr := (h.bounds.labels V hV p.1 p.2 i hn).1
      obtain ⟨ψ, hψ, _⟩ := hm.1
      have hu := (P.rows.center.existsUnique_iff p.1).mpr ⟨ψ, hψ⟩
      exact ⟨(p, i), ⟨hu.unique hr hm.1, hn, L.visible i hi⟩, rfl⟩
    · exact (hp (ite_eq_right hm)).elim
  have heval (p : P.Pair V) : P.restrictValues ν c e p = ∑ i ∈ L.active, w i * a i p := by
    by_cases hm : P.MapsTo ν c p
    · simp only [restrictValues, a, ite_eq_left hm, he p hm, LeviEvaluation.eval_apply, w]
    · simp [restrictValues, a, hm]
  constructor
  · apply hA.subset
    intro p hp
    by_contra hn
    apply hp
    rw [heval]
    exact Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _
      (Classical.byContradiction fun hne => hn (ha i hi hne))
  · have hs (i : I) (hi : i ∈ L.active) : HasSum (a i) (P.transferredPart V ν c i) := by
      have hsum : Summable (a i) := summable_of_hasFiniteSupport (hA.subset (ha i hi))
      have hts : ∑' p, a i p = P.transferredPart V ν c i := by
        rw [hsum.tsum_prod]
        unfold transferredPart
        apply tsum_congr
        intro ν'
        apply tsum_congr
        intro c'
        by_cases hm : P.rows.center.Related ν' ν ∧ SphericalTransfer P.rows.satake c' c <;>
          simp only [a, MapsTo, hm, ↓reduceIte]
      exact hts ▸ hsum.hasSum
    rw [LeviEvaluation.eval_apply]
    exact (hasSum_sum (s := L.active) (f := fun i p => w i * a i p)
      (a := fun i => w i * P.transferredPart V ν c i)
      fun i hi => (hs i hi).mul_left (w i)).congr_fun heval

end DiscreteSource

set_option maxHeartbeats 1000000 in
/-- Apply the single-datum summation with the enlarged ramification set and
use linearity over the finite set of endoscopic data at the given level. -/
theorem adelicWeightedTransfer : AdelicWeightedTransferStatement.{v,w,v',w',u} := by
  intro F _ _ G _ _ _ D K ram I S B N h V hV ν c L e he
  have hp (j : B.J) (hj : j ∈ B.E V) := (B.source j).weighted_sum (h.each j)
    (Finset.union_subset hV ((B.level V hV j).mp hj)) ν c L (e j) (he j hj)
  refine ⟨hp, ?_⟩
  unfold AdelicEndoscopicFamily.weightedEndoscopic AdelicEndoscopicFamily.atPair
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(hp j hj).2.tsum_eq, map_smul, smul_eq_mul]

end Langlands.Stabilization.Spectral
