import Langlands.Covering.KazhdanPatterson.KPOrdinaryPacketDetectionStatement
import Langlands.Covering.KazhdanPatterson.KPOrdinaryPacketMultiplicityProof
import Langlands.Covering.KazhdanPatterson.KPOrdinaryDiscreteExpansionProof
import Langlands.Covering.KazhdanPatterson.KPDiscreteWordDetectionProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoDiscreteMomentReductionProof
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation CompletionPadic
open Langlands.Unramified Langlands.Correspondence
open RankTwoMoments Langlands.BaseChange
open OperatorDeterminantSlice

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

open Langlands.HarmonicAnalysis Langlands.Archimedean
open scoped _root_.InnerProductSpace Manifold ContDiff Classical

open Langlands.HarmonicAnalysis.Distribution Filter

private theorem pair_of_invariants (x y : Pair)
    (h : RankTwoMoments.trace x = RankTwoMoments.trace y ∧ det x = det y) :
    Eigenvalues.ofTuple x = Eigenvalues.ofTuple y := by
  apply Eigenvalues.eulerPolynomial_injective
  have e (z : Pair) : (Eigenvalues.ofTuple z).eulerPolynomial =
      1 - Polynomial.C (RankTwoMoments.trace z) * Polynomial.X + Polynomial.C (det z) * Polynomial.X ^ 2 := by
    rw [Eigenvalues.eulerPolynomial_ofTuple, Fin.prod_univ_two, RankTwoMoments.trace, det,
      map_add, map_mul]
    ring
  rw [e, e, h.1, h.2]

private theorem one_ordinary_term {W I F : Type} (p : F → I → ℂ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type} [TopologicalSpace M] (J : ModelWithCorners ℝ E M)
    {G : Type} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace M G] [LieGroup J ∞ G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsHaarMeasure]
    (P : I → ManifoldTestFunction J G → ℂ) (hP : ∀ k, KPManifoldTraceFactor J ν (P k))
    (d : I → ℝ) (e : ℝ) (u : ℂ) (q : F → ℂ) (Q : ManifoldTestFunction J G → ℂ)
    (hu : ‖u‖ = 1) (hQ : KPManifoldTraceFactor J ν Q)
    (h : ∀ (r : ℝ) (f : F) (t : ManifoldTestFunction J G),
      KPDiscreteHeckeMoment W (Sum.elim (fun k => if d k = r then p f k * P k t else 0)
        (fun _ : Unit => -(if e = r then u * q f * Q t else 0)))) :
    KPDiscreteSquareComparison W I Unit F (fun f => Sum.elim (p f) (fun _ => q f)) := by
  let R : I ⊕ Unit → ManifoldTestFunction J G → ℂ := Sum.elim P (fun _ => Q)
  have hR : ∀ k, KPManifoldTraceFactor J ν (R k) := by
    rintro (a | l)
    · exact hP a
    · exact hQ
  unfold KPManifoldTraceFactor at hR
  choose H add ip complete σ hc hiso hirr ht using hR
  refine kpDiscreteManifoldMomentReduction W I Unit F _ E M J G ν H σ hc hiso hirr
    (fun k t => (ht k t).1) (Sum.elim d (fun _ => e)) (fun _ => u) (fun _ => hu) ?_
  intro r f t
  convert h r f t using 1
  funext k
  cases k with
  | inl i => simp only [Sum.elim_inl, one_mul, ← (ht (.inl i) t).2, R]
  | inr l =>
    simp only [Sum.elim_inr, neg_mul, ← (ht (.inr l) t).2, R]
    split <;> simp

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Use a test positive on the distinguished index to find the unique matching
ordinary contribution. Reuse this index for every label and test. -/
theorem kpOrdinaryPacketDetection : KPOrdinaryPacketDetectionStatement := by
  classical
  intro hres K _ _ _ V W π A hA horth hdense w₀ C I i₀ i z y hy H Z _ _ _ _ _ _ _ _ _ _ m _
    j ε U _ _ ρ hρ hi hg F p E _ _ _ M _ J G _ _ _ _ _ _ _ _ ν _ Test d P hP B h
  let O := {l : A // OutsideSpherical (K := K) V l.val}
  obtain ⟨x, hx, hsum⟩ := kpOrdinaryDiscreteExpansion K V A hA horth hdense
  let s := {l : O | ∀ w, RankTwoMoments.trace (x l w) = RankTwoMoments.trace (y w) ∧
    det (x l w) = det (y w)}
  let b (r : ℝ) (f : F) (t : Test) (l : O) := kpDiscreteTraceWeight A (B r f t) l.val.val
  let L (r : ℝ) (f : F) (t : Test) (l : List (W × ℕ × ℤ)) :=
    operatorTrace (ordinaryDiscrete (K := K) (ordinaryWordOperator (K := K) V l * B r f t))
  have hb (r f t) : KPDiscreteWordSum x (b r f t) (L r f t) :=
    hsum _ (h r f t).1 (h r f t).2.1
  let _ : ∀ v, Fintype (Z v) := fun v => Fintype.ofFinite _
  obtain ⟨f, a, ha, hf⟩ := exists_integral_product_test m ρ hρ i₀ hi
  let f₀ : F := ⟨fun v => antiGenuineProjection (j v) (ε v) (f v), fun v a x => by
    simpa only [Units.val_inv_eq_inv_val] using
      isAntiGenuine_antiGenuineProjection (j v) (ε v) (f v) a x⟩
  have hp (k : I) : p f₀ k = (a k : ℂ) := by
    refine Eq.trans ?_ (hf k)
    exact Finset.prod_congr rfl fun v _ =>
      distribution_antiGenuineProjection (m v) (ρ k v) (hρ k v) (j v) (ε v) (hg k v) (f v)
  let c (k : I) : ℝ := if d k = d i₀ then (a k : ℝ) else 0
  have hc (k : I) : 0 ≤ c k := by unfold c; split <;> positivity
  have hc₀ : 0 < c i₀ := by simpa [c] using (Nat.pos_of_ne_zero ha)
  have hpos : ∃ t, 0 < (∑' l : s, b (d i₀) f₀ t l.val).re := by
    refine (kpDiscreteWordDetection W C O I w₀ z x y hy i c hc ⟨i₀, hc₀⟩ E M J G ν P
      (b (d i₀) f₀) hP ?_).2
    intro t
    obtain ⟨a', T, hs, hfi, he, hl⟩ := (h (d i₀) f₀ t).2.2
    refine ⟨a', T, L (d i₀) f₀ t, hs, hb _ _ _, hl, hfi, fun k => ?_⟩
    rw [he k, hp k]
    unfold c
    split <;> simp
  obtain ⟨t₀, ht₀⟩ := hpos
  have hn : Nonempty (↥s) := by
    by_contra! hempty
    simp only [tsum_empty, Complex.zero_re, lt_self_iff_false] at ht₀
  obtain ⟨l⟩ := hn
  obtain ⟨hu, hw⟩ := kpOrdinaryPacketMultiplicity hres K V A hA x y hx
  have hev (w : W) : Eigenvalues.ofTuple (x l.val w) = Eigenvalues.ofTuple (y w) :=
    pair_of_invariants _ _ (l.property w)
  obtain ⟨D, hD⟩ := (hx l.val).2
  refine ⟨l.val.val.val, l.val.val.property, ?_, ⟨D, ?_⟩, ?_, ⟨f₀, t₀, ?_⟩, ?_⟩
  · intro w
    unfold RankTwoMoments.eval
    rw [← hev w]
    exact (hx l.val).1 w
  · rw [← funext hev]
    exact hD
  · obtain ⟨t, ht, _⟩ := hD
    exact ⟨fun _ => D, fun _ => t, fun _ _ _ => Subsingleton.elim _ _, fun _ => ht,
      fun _ _ => Eventually.of_forall fun _ _ _ => rfl⟩
  · rw [← hw l]
    exact ht₀
  · intro e u q Q hn hQ hfact
    refine one_ordinary_term p J ν P hP d e u q Q hn hQ ?_
    intro r f' t
    obtain ⟨a', T, hs, hfi, he, hl⟩ := (h r f' t).2.2
    have hj : KPDiscreteWordFibre x (b r f' t) y (fun _ : Unit => l.val) := by
      refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun k _ => ⟨?_, fun hk => ?_⟩⟩
      · rintro ⟨_, rfl⟩
        exact l.property
      exact ⟨(), congrArg Subtype.val (hu.elim l ⟨k, hk⟩)⟩
    refine kpSignedPacketMoment W C O I Unit w₀ y hy z x a' (b r f' t) T (L r f' t) hs
      (hb _ _ _) hl i _ hfi hj _ (fun k => (he k).symm) (fun _ => ?_)
    exact congrArg Neg.neg (hfact r f' t).symm

end Langlands.KazhdanPatterson
