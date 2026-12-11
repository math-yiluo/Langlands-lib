import Langlands.Covering.CentralCoverBruhatAbsoluteBound
import Langlands.Covering.CentralCoverBruhatPieceProperties
import Langlands.Covering.CentralCoverProperBruhatPairing
import Langlands.Covering.CentralCoverEisensteinConstantTerm
import Langlands.Covering.CentralCoverConstantTermSummandExponents
import Langlands.Global.CuspidalTestExpansion.PieceProperties
import Langlands.Global.AdelicConstantTermTransitivity
import Langlands.Global.AdelicGoodPositionIwasawaCompactProof
import Langlands.Global.AdelicIntertwiningElementaryChainStatement
import Langlands.Global.AdelicRootHyperplaneReduction

/-!
# Testing the covering Bruhat expansion on a standard Levi
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open StandardParabolicFamily EisensteinConstantTerm
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint adelicDifferentialCommutator_of_smooth)

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J I₁ J₁ : StandardIndex F G fam.i fam.ν}
  {n : normalizerPoints fam.i}

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

set_option maxHeartbeats 1300000 in
/-- The summand associated with a standard piece uses the actual parabolic,
Levi and radical schemes of the standard family. -/
def _root_.Langlands.Global.StandardParabolicFamily.StandardBruhatPiece.toConstantTermSummand
    (pc : StandardBruhatPiece fam I J I₁ J₁ n)
    {K : Subgroup (AdelicGroupPoints F G)} (h₀ : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K) :
    ConstantTermSummand (fam.p I) (fam.iU I) (fam.p J) (fam.iU J) (fam.l J) fam.i K where
  w := n.val
  P' := fam.P I₁
  U' := fam.U I₁
  Q' := fam.P J₁
  V' := fam.U J₁
  M₁ := fam.M I₁
  M₁' := fam.M J₁
  f := pc.source.inclusion
  iU' := fam.iU I₁
  g' := pc.target.inclusion
  iV' := fam.iU J₁
  l₁ := fam.l I₁
  l₁' := fam.l J₁
  c := pc.conjugation
  τ := fam.torus I₁
  τ' := fam.torus J₁
  affineP' := fam.affineP I₁
  affineU' := fam.affineU I₁
  affineV' := fam.affineU J₁
  affineHomV' := IsClosedSubgroup.isAffineHom (fam.isUnipotentRadical J₁).1.isClosedSubgroup
  finiteTypeV' := by let := (fam.isUnipotentRadical J₁).1.smooth; infer_instance
  closedP := by rw [pc.source.inclusion_comp]; exact fam.isClosedImmersion_p I₁
  closedU := by rw [pc.source.inclusion_comp]; exact fam.closedU I₁
  closedV := by rw [pc.target.inclusion_comp]; exact fam.closedU J₁
  parabolicP := by rw [pc.source.inclusion_comp]; exact (fam.isCompatible I₁).parabolic
  radicalU := fam.isUnipotentRadical I₁
  parabolicQ := by rw [pc.target.inclusion_comp]; exact (fam.isCompatible J₁).parabolic
  radicalV := fam.isUnipotentRadical J₁
  datum := pc.geometry
  iwasawa := (pc.iwasawa K h₀).1
  levi := (fam.isCompatible I₁).levi
  weyl := by rw [pc.source.inclusion_comp, pc.target.inclusion_comp]; exact pc.weylLevi
  τ_comp := by rw [pc.source.inclusion_comp, fam.torus_comp]
  τ'_comp := by rw [pc.target.inclusion_comp, fam.torus_comp]
  normalizing := n.property
  radical_le := by
    rw [pc.target.inclusion_comp]
    exact fam.radical_le_of_le ((fam.le_iff_range_le J₁ J).mpr
      (SubgroupFunctor.range_le_of_factor pc.target.inclusion pc.target.inclusion_comp))
  levi_le := by
    rw [pc.target.inclusion_comp, (fam.isCompatible J₁).levi_eq, (fam.isCompatible J).levi_eq]
    have h := (fam.le_iff_range_le J₁ J).mpr
      (SubgroupFunctor.range_le_of_factor pc.target.inclusion pc.target.inclusion_comp)
    exact (((standardParabolicOrder F G fam.connectedReductive fam.T fam.i fam.maximalSplit
      fam.ν fam.generic).1 J₁.val J.val J₁.2 J.2).2 h).1

variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- The outer coset sum of a full target piece reduces to its inner integral. -/
theorem coverFullPieceSeries (t : NestedLeviParabolic fam J₁ J) (hFull : J₁ = J)
    (f : E → ℂ) (hInv : ∀ a : rationalSubgroup F G, a.val ∈ rationalImage F (t.inclusion ≫ fam.p J) →
      ∀ e, f (σ a * e) = f e) (e : E) :
    ∑' c : RelativeRationalCosets F (t.inclusion ≫ fam.p J) (fam.p J),
      f (rationalImageLift (fam.p J) σ c.out * e) = f e := by
  have hle : rationalImage F (fam.p J) ≤ rationalImage F (t.inclusion ≫ fam.p J) := by
    rw [t.inclusion_comp, hFull]
  have : Subsingleton (RelativeRationalCosets F (t.inclusion ≫ fam.p J) (fam.p J)) :=
    ⟨fun a b => by
      induction a using Quotient.inductionOn with
      | _ x =>
        induction b using Quotient.inductionOn with
        | _ z =>
          apply Quotient.sound
          show QuotientGroup.rightRel _ x z
          rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf]
          exact hle (Subgroup.mul_mem _ z.2 (Subgroup.inv_mem _ x.2))⟩
  let c₀ : RelativeRationalCosets F (t.inclusion ≫ fam.p J) (fam.p J) := Quotient.mk _ 1
  rw [tsum_eq_single c₀ (fun c hc => (hc (Subsingleton.elim _ _)).elim)]
  exact hInv _ (hle c₀.out.property) e

local notation "ML" => fam.M J
local notation "qL" => (fam.l J ≫ fam.p J)
local notation "iL" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F ML G qL)
local notation "EL" => CoverPullback π iL
local notation "πL" => coverPullbackProjection π iL
local notation "σL" => coverPullbackRationalLift qL hσ
local notation "liftL" => isRationalLift_coverPullback qL hσ
local notation "aL" => coverPullbackToAmbient π iL
local notation "μL" => coverNormOneQuotientMeasure (coverPullback qL hπ) liftL

variable {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)

set_option maxHeartbeats 1200000 in
include hN in
/-- A continuous, moderately growing section invariant under the lifted rational
parabolic is integrable against a cuspidal norm-one test. -/
theorem coverLeviTestIntegrand_integrable_of_moderateGrowth (f : E → ℂ) (hf : Continuous f)
    (hInv : ∀ a : rationalSubgroup F G, a.val ∈ rationalImage F (fam.p J) → ∀ e, f (σ a * e) = f e)
    (hGrow : HasModerateGrowth rho π f)
    {H : Subgroup (InfiniteAdelicGroupPoints F ML)} (hH : CompactIwasawa.IsMaximalCompact H)
    (ψ : EL → ℂ) (hψ : IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
      (adelicDifferentialCommutator_of_smooth F ML (fam.leviSmooth J)) πL (σL).range H (rho.restrict qL) ψ)
    (hc : IsCoverCuspidal πL σL ψ) (y : E) :
    Integrable (coverNormOnePairingIntegrand liftL (coverPullbackRestriction (π := π) qL y f) ψ 1) μL := by
  let hM := (fam.isCompatible J).levi.isConnectedReductive
  let : IsAffineHom (fam.M J).X.hom := hM.isAffineHom
  let fL := coverPullbackRestriction (π := π) qL y f
  have hfL : Continuous fL := hf.comp ((continuous_coverPullbackToAmbient π iL).mul continuous_const)
  have hInvL : IsLeftInvariantUnder (σL).range fL := by
    rintro z ⟨b, rfl⟩ x
    change f (aL (σL b * x) * y) = f (aL x * y)
    rw [map_mul, mul_assoc, coverPullbackToAmbient_rationalLift]
    apply hInv
    exact rationalImage_comp_le (fam.l J) (fam.p J)
      (by obtain ⟨r, hr⟩ := b.property; exact ⟨r, congrArg (AdelicGroupPoints.map F ML G qL) hr⟩)
  have hGrowL : HasModerateGrowth (rho.restrict qL) πL fL := by
    obtain ⟨C, D, hC, hD, hbd⟩ := (coverModerateGrowth_iff_heightBound rho hN f).mp hGrow
    have height_ge (x : AdelicGroupPoints F G) := one_le_adelicHeight F G rho hN x
    refine (coverModerateGrowth_iff_heightBound (rho.restrict qL) hN fL).mpr
      ⟨C * adelicHeight F G rho (π y) ^ D, D, mul_pos hC
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le (height_ge _)) _), hD, fun x => ?_⟩
    have hRestrict : adelicHeight F G rho (π (aL x)) = adelicHeight F ML (rho.restrict qL) (πL x) := by
      rw [coverPullback_commutes]
      rfl
    change ‖f (aL x * y)‖ ≤ _
    refine (hbd _).trans ?_
    rw [map_mul, ← hRestrict]
    let height := adelicHeight F G rho
    have h₀ (g : AdelicGroupPoints F G) := zero_le_one.trans (height_ge g)
    calc
      C * height (π (aL x) * π y) ^ D ≤ C * (height (π (aL x)) * height (π y)) ^ D :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h₀ _) (adelicHeight_mul_le F G rho hN _ _) hD) hC.le
      _ = C * height (π y) ^ D * height (π (aL x)) ^ D := by
        rw [Real.mul_rpow (h₀ _) (h₀ _)]
        ring
  exact integrable_coverNormOnePairing_of_cuspidal (coverPullback qL hπ) liftL (rho.restrict qL) hN
    (fam.leviSmooth J) (adelicDifferentialCommutator_of_smooth F ML (fam.leviSmooth J))
    hM hH hfL hInvL hGrowL hψ hc 1

private theorem sourceIwasawa {K : Subgroup (AdelicGroupPoints F G)}
    (h₀ : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K) (I : StandardIndex F G fam.i fam.ν) :
    IsIwasawaCompact (fam.p I) K := by
  apply h₀.of_range_le
  apply (fam.le_iff_range_le _ _).mp
  rw [← fam.indexOfSimpleRoots_simpleRootsOfIndex I, fam.indexOfSimpleRoots_le]
  exact Finset.empty_subset _

section Expansion

variable [Fintype (relativeWeylGroup fam.i)] [Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (h₀ : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  {W : Type u} [Fintype W]
  {source target : W → StandardIndex F G fam.i fam.ν}
  {rep : W → normalizerPoints fam.i}
  (pc : ∀ w, StandardBruhatPiece fam I J (source w) (target w) (rep w))
  {jI : parabolicUnipotentImage F (fam.p I) (fam.iU I) →* E}
  {jJ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)) →* E}
  (hjI : IsUnipotentLift π σ _ jI) (hjJ : IsUnipotentLift π σ _ jJ)
  (jS : ∀ w, AdelicSubgroupPoints.adelicPoints F G
    (SubgroupFunctor.range (fam.iU (source w) ≫ (pc w).source.inclusion ≫ fam.p I)) →* E)
  (jT : ∀ w, AdelicSubgroupPoints.adelicPoints F G
    (SubgroupFunctor.range (fam.iU (target w) ≫ (pc w).target.inclusion ≫ fam.p J)) →* E)
  (hjS : ∀ w, IsUnipotentLift π σ _ (jS w)) (hjT : ∀ w, IsUnipotentLift π σ _ (jT w))
  (hrho : IsClosedSubgroup rho)
  (φ : E → ℂ)

local notation "rI" => fam.rootPresentation I
set_option quotPrecheck false in
local notation "hA" => (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
set_option quotPrecheck false in
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1
local notation "hI" => sourceIwasawa h₀ I
local notation "S[" w "]" => StandardBruhatPiece.toConstantTermSummand (pc w) h₀
set_option quotPrecheck false in
local notation "Pint[" w "," lam "]" => intertwiningIntegral S[w].iwasawa π σ S[w].iU'
  (S[w].iV' ≫ S[w].g' ≫ fam.p J) (jT w) S[w].w
    (coverSubgroupConstantTerm (S[w].iU' ≫ S[w].f ≫ fam.p I) (jS w) φ) (parameterRestrict S[w].f lam)
local notation "series[" w "," lam "]" => ConstantTermSummand.coverTerm S[w] π σ (jS w) (jT w) φ lam
local notation "ct[" lam "]" =>
  coverSubgroupConstantTerm (fam.iU J ≫ fam.p J) jJ (eisensteinSeries hI π σ φ lam)

/-- In the regular convergence region the norm-one cuspidal test of a
covering Eisenstein constant term is the sum of the tested Bruhat pieces.
Each test is integrable. Proper target pieces give zero and full target
pieces reduce to their inner intertwining integrals. -/
def CoverStandardBruhatTestExpansionStatement : Prop :=
  have := hN
  have := hrho
  have := hjI
  have := hjJ
  have := hjS
  have := hjT
  have := ‹IsTopologicalGroup E›
  have := ‹Fintype (relativeWeylGroup fam.i)›
  have := ‹Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left›
  IsDoubleCosetRepresentatives F (fam.p J) (fam.p I) (fun w : W => (rep w).val) →
    Continuous φ → IsLeftInvariantUnder (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) jI) φ →
    HasModerateGrowth rho π φ →
    ∃ R : ℝ, ∀ lam, ParabolicRootPresentation.IsRegularParameter rI hA hT R lam →
      (∀ w, target w = J → series[w, lam] = Pint[w, lam]) ∧
      ∀ (H : Subgroup (InfiniteAdelicGroupPoints F ML)), CompactIwasawa.IsMaximalCompact H →
      ∀ ψ : EL → ℂ, IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
        (adelicDifferentialCommutator_of_smooth F ML (fam.leviSmooth J)) πL (σL).range H (rho.restrict qL) ψ →
      IsCoverCuspidal πL σL ψ → ∀ y : E,
      let pair := fun f => coverNormOnePairingIntegrand liftL (coverPullbackRestriction (π := π) qL y f) ψ 1
      (∀ w, Integrable (pair series[w, lam]) μL) ∧
      (∀ w, target w ≠ J → (∫ x, pair series[w, lam] x ∂μL) = 0) ∧
      Integrable (pair ct[lam]) μL ∧
      (∫ x, pair ct[lam] x ∂μL) = ∑ w, ∫ x, pair series[w, lam] x ∂μL

set_option maxHeartbeats 5200000 in
theorem coverStandardBruhatTestExpansion :
    CoverStandardBruhatTestExpansionStatement hπ hσ rho hN h₀ pc hjI hjJ jS jT hjS hjT hrho φ := by
  intro hrep hφ hφinv hφgrowth
  classical
  let S := fun w => S[w]
  let hG := fam.connectedReductive
  let hU := fam.isUnipotentRadical I
  let hQ := (fam.isCompatible J).parabolic
  let hV := fam.isUnipotentRadical J
  choose R₁ hR₁ using fun w : W =>
    coverBruhatPieceProperties rI hA hT hI (S w) hπ hσ hjI hjJ (hjS w) (hjT w) rho hN hrho φ
      hG hU hQ hV hφ hφinv hφgrowth
  obtain ⟨R₂, hR₂⟩ :=
    coverEisensteinBruhatAbsoluteBound (fam.p I) (fam.p J) (fam.iU J)
      (fun w : W => (S w).w) (fun w => rationalImage F ((S w).g' ≫ fam.p J))
      hπ hσ jJ hjJ rI hA hT hI hjI rho hN hrho φ
      hG hU hV hrep (fun w => (S w).datum.rationalImage_right) hφ hφinv hφgrowth
  obtain ⟨R₃, hR₃⟩ := coverEisensteinConstantTerm F G (fam.P I) (fam.M I) (fam.U I) (fam.P J) (fam.U J)
    (fam.A I) (fam.p I) (fam.iU I) (fam.l I) (fam.a I) rI hA hT (fam.p J) (fam.iU J)
    W (fun w => (S w).w) (fun w => (S w).P') (fun w => (S w).U') (fun w => (S w).Q') (fun w => (S w).V')
    (fun w => (S w).f) (fun w => (S w).iU') (fun w => (S w).g') (fun w => (S w).iV')
    hG hU hQ hV hrep (fun w => (S w).parabolicP) (fun w => (S w).radicalU)
    (fun w => (S w).parabolicQ) (fun w => (S w).radicalV) (fun w => (S w).datum)
    E π σ hπ hσ jI jJ jS jT hjI hjJ hjS hjT K hI (fun w => (S w).iwasawa) rho φ hφ hφinv hφgrowth
  refine ⟨max (∑ w, |R₁ w|) (max R₂ R₃), fun lam hlam => ?_⟩
  have hreg {R : ℝ} (hR : R ≤ max (∑ w, |R₁ w|) (max R₂ R₃)) :
      ParabolicRootPresentation.IsRegularParameter rI hA hT R lam :=
    ParabolicRootPresentation.IsRegularParameter.mono rI hA hT hR hlam
  have hProp (w : W) := hR₁ w lam (hreg
    ((le_abs_self _).trans ((Finset.single_le_sum (f := fun z => |R₁ z|) (fun z _ => abs_nonneg (R₁ z))
      (Finset.mem_univ w)).trans (le_max_left _ _))))
  obtain ⟨C, D, hC, hD, hBd⟩ := hR₂ lam (hreg ((le_max_left _ _).trans (le_max_right _ _)))
  have hAbs (w : W) (e : E) :
      (∑' c : RelativeRationalCosets F ((pc w).target.inclusion ≫ fam.p J) (fam.p J),
        ‖Pint[w, lam] (rationalImageLift (fam.p J) σ c.out * e)‖ₑ) ≤
      ENNReal.ofReal (C * adelicHeight F G rho (π e) ^ D) := by
    obtain ⟨hs, hb⟩ := hBd e w
    let b (c : RelativeRationalCosets F ((pc w).target.inclusion ≫ fam.p J) (fam.p J)) :=
      ‖coverStabilizerIntegral (fam.p I) (fam.p J) (fam.iU J) (S w).w (σ := σ) (jV := jJ)
        (parameterTwist hI π φ lam) (rationalImageLift (fam.p J) σ c.out * e)‖
    have hEq : (∑' c : RelativeRationalCosets F ((pc w).target.inclusion ≫ fam.p J) (fam.p J),
        ‖Pint[w, lam] (rationalImageLift (fam.p J) σ c.out * e)‖ₑ) =
        ∑' c, ENNReal.ofReal (b c) := by
      refine tsum_congr fun c => ?_
      have hId := ((hProp w).1 (rationalImageLift (fam.p J) σ c.out * e)).2
      exact (congrArg (fun z : ℂ => ‖z‖ₑ) hId).trans (ofReal_norm _).symm
    rw [hEq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (show Summable b from hs)]
    exact ENNReal.ofReal_le_ofReal (show (∑' c, b c) ≤ _ from hb)
  have hFull (w : W) (hw : target w = J) : series[w, lam] = Pint[w, lam] := by
    funext x
    exact coverFullPieceSeries (pc w).target hw Pint[w, lam] (hProp w).2.2.2.1 x
  refine ⟨hFull, ?_⟩
  intro H hH ψ hψ hCusp y pair
  have hEach (w : W) : Integrable (pair series[w, lam]) μL ∧
      (target w ≠ J → (∫ x, pair series[w, lam] x ∂μL) = 0) := by
    by_cases hw : target w = J
    · rw [hFull w hw]
      have hInv : ∀ a : rationalSubgroup F G, a.val ∈ rationalImage F (fam.p J) →
          ∀ e, Pint[w, lam] (σ a * e) = Pint[w, lam] e := by
        intro a ha e
        apply (hProp w).2.2.2.1 a _ e
        change a.val ∈ rationalImage F ((pc w).target.inclusion ≫ fam.p J)
        rwa [(pc w).target.inclusion_comp, hw]
      exact ⟨coverLeviTestIntegrand_integrable_of_moderateGrowth hπ hσ rho hN Pint[w, lam] (hProp w).2.1
        hInv (hProp w).2.2.1 hH ψ hψ hCusp y, fun h => (h hw).elim⟩
    · have hlt : target w < J := lt_of_le_of_ne ((fam.le_iff_range_le _ _).mpr
        (SubgroupFunctor.range_le_of_factor (pc w).target.inclusion (pc w).target.inclusion_comp)) hw
      obtain ⟨hInt, hZero⟩ := coverProperBruhatPairing (pc w).target hπ hσ rho hN (jT w) (hjT w)
        hlt Pint[w, lam] (hProp w).2.1 (hProp w).2.2.2.1 (hProp w).2.2.2.2 C D hC hD
        (hAbs w) H hH ψ hψ hCusp y
      exact ⟨hInt, fun _ => hZero⟩
  have hCT (e : E) : ct[lam] e = ∑ w, series[w, lam] e :=
    (hR₃ lam (hreg ((le_max_right _ _).trans (le_max_right _ _))) e).2.2
  have hPair : pair ct[lam] = ∑ w, pair series[w, lam] := by
    funext x
    simp only [pair, coverNormOnePairingIntegrand, coverNormOneRationalRestriction, mul_one,
      coverPullbackRestriction_apply, hCT, Finset.sum_mul, Finset.sum_apply]
  refine ⟨fun w => (hEach w).1, fun w => (hEach w).2, ?_, ?_⟩
  · rw [hPair]
    exact integrable_finsetSum' _ fun w _ => (hEach w).1
  · simp only [hPair, Finset.sum_apply]
    exact integral_finsetSum _ (fun w _ => (hEach w).1)

end Expansion

end Langlands.Covering.CentralCover
