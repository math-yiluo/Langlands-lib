import Langlands.Global.GeneralLinearResidualDatumEqualRanks
import Langlands.Global.GeneralLinearResidualDatumRemainingJumps

/-! # All inducing ranks of a residual summand coincide -/
noncomputable section
open MeasureTheory NumberField CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.Analysis Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open DatumGramContour (sourceLabels)
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a b : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {φ : AdelicGL F (a + 1) → ℂ} {s : Fin b → ℂ}

theorem HasDatumPacketEvaluation.speh_of_noObstruction (H : HasDatumPacketEvaluation d hd S φ s)
    (hb : 1 < b) (h : ¬ HasObstructedPair d (sourceLabels S)) :
    HasResidualSpehShape F d (datumNormTwists F S s) := by
  obtain ⟨hS, hφ, f, hf, hs, w, hp⟩ := H
  obtain ⟨C, hc, c, _, he⟩ := exists_initialPairing F a d hd hS hφ
  obtain ⟨u, hu, hint, hav⟩ := C.expansion_of_noObstruction hc hb hS hφ h hf hs
  let v := projectedDatumPacket F a d hd hS hφ hf hs
  have hg : HasIntervalGramExpansion v (HasCommonDatumClass F S) := by
    rw [hasIntervalGramExpansion_iff]
    have hpair : (fun y z => ⟪v y, v z⟫_ℂ) = (c : ℂ) • C.averagedPairing hc φ f u := by
      rw [← C.initialPairing_eq_averagedPairing hc hint]
      exact funext fun y => funext fun z => he u hu hf hs y z
    rw [hpair]
    exact Submodule.smul_mem _ _ hav
  have hm : HasHeightShiftMajorant v (fun z => HasResidualSpehShape F d (datumNormTwists F S z)) :=
    hg.bound.majorant fun ha e => ha.speh F hb hS e
  exact hm.of_pairing w hp

variable {k : ℕ} {n : Fin k → ℕ} {V : ∀ i, CuspidalOperatorRealization F (n i)}

/-- The inducing classes agree with the twists from a higher packet admitting
an exponential evaluation, with equal ranks and an obstructed inversion. -/
def HasEqualRankPacketSupport (a : ℕ) (n : Fin k → ℕ) (V : ∀ i, CuspidalOperatorRealization F (n i)) : Prop :=
  ∃ (b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
    (S : ∀ i, CuspidalOperatorRealization F (d i)) (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (S i))
    (φ : AdelicGL F (a + 1) → ℂ) (s : Fin b → ℂ),
    3 ≤ b ∧ (∀ i j, d i = d j) ∧ HasObstructedPair d (sourceLabels S) ∧
    (∀ i, HasIrreducibleAdmissibleComponents (Q i)) ∧ HasDatumPacketEvaluation d hd S φ s ∧
    ∃ e : Fin k ≃ Fin b, ∀ i, (⟨n i, (V i).isoClass⟩ : PositiveRankCuspidalClass F) =
      ⟨d (e i), (datumNormTwists F S s (e i)).isoClass⟩

theorem HasEqualRankPacketSupport.equalRanks (H : HasEqualRankPacketSupport a n V)
    (i j : Fin k) : n i = n j := by
  obtain ⟨_, d, _, _, _, _, _, _, hr, _, _, _, e, he⟩ := H
  have h (l : Fin k) : n l = d (e l) := congrArg PositiveRankCuspidalClass.rankIndex (he l)
  exact (h i).trans ((hr _ _).trans (h j).symm)

theorem HasResidualSpehShape.equalRanks (H : HasResidualSpehShape F n V)
    (i j : Fin k) : n i = n j := by
  obtain ⟨m, r, T, _, _, he⟩ := H
  have h (l : Fin k) : n l = r := by
    have hm : (⟨n l, (V l).isoClass⟩ : PositiveRankCuspidalClass F) ∈
        Finset.univ.val.map (fun i => (⟨n i, (V i).isoClass⟩ : PositiveRankCuspidalClass F)) :=
      Multiset.mem_map.mpr ⟨l, by simp, rfl⟩
    rw [he] at hm
    obtain ⟨p, _, hp⟩ := Multiset.mem_map.mp hm
    exact congrArg PositiveRankCuspidalClass.rankIndex hp.symm
  exact (h i).trans (h j).symm

private theorem transfer_shape (e : Fin k ≃ Fin b) (he : ∀ i,
    (⟨n i, (V i).isoClass⟩ : PositiveRankCuspidalClass F) = ⟨d (e i), (S (e i)).isoClass⟩)
    (hs : HasResidualSpehShape F d S) : HasResidualSpehShape F n V := by
  obtain ⟨m, t, A, hm, hA, hclasses⟩ := hs
  refine ⟨m, t, A, hm, hA, Eq.trans ?_ hclasses⟩
  let c (i : Fin b) : PositiveRankCuspidalClass F := ⟨d i, (S i).isoClass⟩
  have he' : (fun i => (⟨n i, (V i).isoClass⟩ : PositiveRankCuspidalClass F)) = c ∘ e := funext he
  rw [he', ← Multiset.map_map, Multiset.map_univ_val_equiv]

local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (a + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
variable {W : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F (groupScheme (Fin (a + 1)) (CommRingCat.of F))))}
    {U : IrreducibleOperatorSubquotient F a} {hn : ∑ i, (n i + 1) = a + 1}

/-- The higher-packet alternative for a residual summand may be restricted
to equal ranks and a failure of the direct shift test. -/
theorem speh_or_equalRankPacketSupport {j : U.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization W U j)
    (hW : IsIrreducibleSubrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hGL) W)
    (hres : ¬ W ≤ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hGL)
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
    (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)) (hU : IsFiniteInducedConstituent hn R hR U) :
    HasResidualSpehShape F n V ∨ HasEqualRankPacketSupport a n V := by
  rcases speh_or_higherPacketDetection F a (cuspidalPairGrowth F).equalPairs hj hW hres R hR hU with h | hne
  · exact Or.inl h
  obtain ⟨r, D, hD, T, x, ψ, h, Q, hr, hT, hψ, hh, hs, _, _, hQ, z, hExp, e, he⟩ :=
    exists_datumNormTwists_class_match F a hj hW R hR hU hne
  obtain ⟨f, hf, ht, heq⟩ := exists_normalized_datumProfilePairing F a D hD hT hψ
    ⟨h, hh, hs, fun _ => rfl⟩ hExp
  have hp : HasDatumPacketEvaluation D hD T ψ z := by
    refine ⟨hT, hψ, f, hf, ht, canonicalNormOnePullback hGL (j x), fun y => Eq.trans ?_ (heq y)⟩
    exact (datumProfilePairing_eq_inner F a D hD (φ := ψ)
      (h := fun w => f (w - cuspidalDatumCentreProjection D y))
      (u := projectedDatumPacket F a D hD hT hψ hf ht y) (memLp_datumPacketOnQuotient F a D hD hT hψ
        (hf.comp (contDiff_id.sub (contDiff_const (c := cuspidalDatumCentreProjection D y))))
        (compactSupport_profile_sub ht _)).coeFn_toLp (j x)).symm
  by_cases ho : HasObstructedPair D (sourceLabels T)
  · exact Or.inr ⟨r, D, hD, T, Q, ψ, z, hr, hp.equalRanks, ho, hQ, hp, e, he⟩
  · exact Or.inl (transfer_shape e he (hp.speh_of_noObstruction (by omega) ho))

/-- Under the residual datum hypotheses all positive inducing ranks agree. -/
theorem residual_inducing_ranks_eq {j : U.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization W U j)
    (hW : IsIrreducibleSubrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hGL) W)
    (hres : ¬ W ≤ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hGL)
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
    (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)) (hU : IsFiniteInducedConstituent hn R hR U)
    (i l : Fin k) : n i = n l :=
  (speh_or_equalRankPacketSupport hj hW hres R hR hU).elim
    (fun h => h.equalRanks i l) (fun h => h.equalRanks i l)

theorem residualSpehDatum_of_equalRankEvaluations
    (h : ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
      (a b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
      (S : ∀ i, CuspidalOperatorRealization K (d i)) (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (S i))
      (φ : AdelicGL K (a + 1) → ℂ) (s : Fin b → ℂ),
      3 ≤ b → (∀ i j, d i = d j) → HasObstructedPair d (sourceLabels S) →
      (∀ i, HasIrreducibleAdmissibleComponents (Q i)) → HasDatumPacketEvaluation d hd S φ s →
      HasResidualSpehShape K d (datumNormTwists K S s)) : GeneralLinearResidualSpehDatumStatement := by
  intro K _ _ _ r P hP hres U j hj k n hn V R hR hU
  rcases speh_or_equalRankPacketSupport hj hP hres R hR hU with hs | hp
  · exact hs
  obtain ⟨b, d, hd, S, Q, φ, s, hb, heq, ho, hQ, hE, e, he⟩ := hp
  exact transfer_shape e he (h K r b d hd S Q φ s hb heq ho hQ hE)

end Langlands.Global.GeneralLinearResidual
