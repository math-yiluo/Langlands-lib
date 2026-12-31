import Langlands.Endoscopy.CoTempered.FlagDiagonal
import Langlands.Endoscopy.CoTempered.FlagRawData
import Langlands.Endoscopy.GenericIntertwining.UnramifiedTwistConjugation
import Langlands.Endoscopy.GenericIntertwining.NormalizedValueConjugationProof

/-! # Continuation on the original Levi from one open convergence region -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter _root_.Topology
open scoped NNReal ENNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Series
open GenericIntertwining Mixed FlagLiftProducts Plancherel Plancherel.StandardIntertwining
open Aubert.General Induction OrderedSubgroupFactorization Haar QuotientIntegration

universe g r
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency.types false

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  (A : Series.{g,r,0} (Parameters b k) K) (Q : LeviParabolic A.D.M)

attribute [local instance] domainMeasurable domainBorel pairMeasurable
local notation "Λ" => Parameters b k

/-- A full convergence region meeting the mixed twists, for any compatible
quotient Haar measure. The target is already on the original Levi. -/
def AdmitsRegion : Prop :=
  ∀ (closed : IsClosed (Q.P : Set G)) (proj : Continuous Q.split.projection)
    (iw : ∀ g : G, ∃ p : Q.P, ∃ k : K, g = (p : G) * (k : G))
    (vol : Measure (QuotientSpace (U := A.D.N) Q.N))
    (mu : Measure Q.N) (muI : Measure (A.D.N.subgroupOf Q.N))
    [IsHaarMeasure mu] [mu.Regular] [IsMulRightInvariant mu]
    [IsHaarMeasure muI] [muI.Regular] [IsMulRightInvariant muI]
    (compat : IsCompatible (A.D.N.subgroupOf Q.N) mu muI vol),
    ∃ Ω : Set (unramifiedCharacters A.ν), IsOpen Ω ∧ (∃ x, A.χ x ∈ Ω) ∧
      FullRegion A.D.split A.D.closed Q.split Q.closed K A.compact A.closed closed
        A.iwasawa iw A.projection proj vol mu muI compat A.closedLevi A.A A.ν A.continuous Ω

/-- A meromorphic entry with the prescribed orbit normalization on a
nonempty open set of parameters. -/
def HasEntry (m : ℝ≥0) : Prop :=
  ∃ T, MeromorphicPair K.toSubgroup A.D.toLevi Q A.mixedRep T ∧
    ∃ U : Set Λ, IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U, A.D.toLevi.Realizes Q (A.mixedRep p)
      (volumes A.compact (fun _ _ => m) A.D.toLevi Q) (T p)

variable {A} {B : Series.{g,r,0} (Parameters b k) K}

private theorem oneEntry (I : A.IntegralData B) {m : ℝ≥0}
    (cal : I.Calibrated m (fun _ => 1)) : A.HasEntry I.change.w.pullback m := by
  have c : ScalarRatio (fun _ : Λ => (1 : ℂ)) :=
    ⟨1,1,analyticOnNhd_const,analyticOnNhd_const,⟨0,one_ne_zero⟩,⟨0,one_ne_zero⟩,
      fun _ _ _ => (div_one (1 : ℂ)).symm⟩
  obtain ⟨mer,raw⟩ := cal.raw_first c
  refine ⟨_,mer,interior (A.χ ⁻¹' I.Ω),isOpen_interior,
    ⟨I.x,mem_interior_iff_mem_nhds.mpr I.chamber⟩,?_⟩
  intro p hp
  rw [volumes_eq A.compact _ cal.covers]
  exact raw p (show p ∈ A.χ ⁻¹' I.Ω from interior_subset hp)

private theorem entryOfChange (J : A.WeylChange B) (ent : A.EntireTwists)
    (cov : CoveredPair A.D.toLevi J.w.pullback) (m : ℝ≥0) (hm : m ≠ 0)
    (reg : A.AdmitsRegion J.w.pullback) : A.HasEntry J.w.pullback m := by
  let U := A.D.N
  let W := J.w.pullback.N
  let vol := flagVolume K A.compact U W A.D.closed J.w.pullback.closed cov.1 cov.2 m
  let mu := m • subgroupCompactOpenHaar K A.compact W J.w.pullback.closed
  let muI := sourceIntersectionHaar K A.compact U W A.D.closed J.w.pullback.closed
  let : IsHaarMeasure mu :=
    IsHaarMeasure.smul (subgroupCompactOpenHaar K A.compact W J.w.pullback.closed)
      (ENNReal.coe_ne_zero.mpr hm) ENNReal.coe_ne_top
  let := sourceSubgroupHaar_rightInvariant_of_cover K A.compact W J.w.pullback.closed cov.2
  let := sourceIntersectionHaar_rightInvariant_of_cover K A.compact U W A.D.closed
    J.w.pullback.closed cov.1
  let := flagVolume_positive K A.compact U W A.D.closed J.w.pullback.closed cov.1 cov.2 m hm
  let := flagVolume_locallyFinite K A.compact U W A.D.closed J.w.pullback.closed cov.1 cov.2 m
  have compat := flagVolume_compatible K A.compact U W A.D.closed J.w.pullback.closed cov.1 cov.2 m hm
  obtain ⟨Ω,ho,⟨x,hx⟩,R⟩ := reg J.closed J.projection J.iwasawa vol mu muI compat
  have hx' : ∀ᶠ p in 𝓝 x, A.χ p ∈ Ω :=
    (ent.continuous A.closedLevi).continuousAt (ho.mem_nhds hx)
  let I := IntegralData.ofFull J ent x hx' R.src R.tgt vol mu muI compat A.closedLevi
    R.sq R.full R.rat 1 1 (fun _ => one_ne_zero)
  exact oneEntry I (m := m) ⟨cov,fun _ => rfl,fun _ _ => div_one (1 : ℂ)⟩

variable (A)
local notation "w₀" => A.D.toLevi.directLift Q

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem direct_eq : (w₀).pullback = Q :=
  (w₀).transports_pullback.inj (A.D.toLevi.direct_transports Q)

variable (closed : IsClosed (Q.P : Set G)) (proj : Continuous Q.split.projection)
  (iw : ∀ g : G, ∃ p : Q.P, ∃ k : K, g = (p : G) * (k : G))

private def targetAt : Series.{g,r,0} (Parameters b k) K where
  D := Q.toParabolic
  closed := closed
  projection := proj
  compact := A.compact
  iwasawa := iw
  A := A.A
  rank := A.rank
  ν := A.ν
  continuous := A.continuous
  χ := A.χ

private def directChange : A.WeylChange (targetAt A Q closed proj iw) where
  w := w₀
  closed := by
    change IsClosed ((w₀).pullback.P : Set G)
    rwa [direct_eq A Q]
  projection := by
    change Continuous (w₀).pullback.split.projection
    rwa [direct_eq A Q]
  iwasawa := by
    change ∀ g : G, ∃ p : (w₀).pullback.P, ∃ k : K, g = (p : G) * (k : G)
    rwa [direct_eq A Q]
  identify p := {
    toLinearEquiv := LinearEquiv.refl ℂ _
    isIntertwining' := by
      intro g
      have h : (w₀).levi.symm g = g := by
        apply Subtype.ext
        rw [Lift.levi_symm_apply_coe]
        change (1 : G)⁻¹ * (g : G) * 1 = _
        simp
      ext v
      change A.mixedRep p ((w₀).levi.symm g) v = A.mixedRep p g v
      rw [h] }
  fixed _ _ := rfl

include closed proj iw in
/-- A lift with representative one turns the full-domain rational
operator into an unnormalized entry between the given parabolics. -/
theorem entry_of_region (ent : A.EntireTwists) (cov : CoveredPair A.D.toLevi Q)
    (m : ℝ≥0) (hm : m ≠ 0) (reg : A.AdmitsRegion Q) : A.HasEntry Q m := by
  have h : (directChange A Q closed proj iw).w.pullback = Q := direct_eq A Q
  rw [← h] at cov reg ⊢
  exact entryOfChange (directChange A Q closed proj iw) ent cov m hm reg

end Langlands.Endoscopy.CoTempered.MainDiagram.Series
