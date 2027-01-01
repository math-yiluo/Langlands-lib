import Langlands.Endoscopy.CoTempered.FlagDirectEntry

/-! # Preserving convergence along paths of mixed twists -/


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


/-- One meromorphic operator which realizes the integral throughout an
open set containing a tail of the parameter path. -/
def MixedEntryAlong {M : Subgroup G} {V : Type r} [AddCommGroup V] [Module ℂ V]
    (K : Subgroup G) (P Q : LeviParabolic M) (σ : Λ → Representation ℂ M V)
    (ν : Measure (WeylQuotient P.N Q.N 1)) (path : ℕ → Λ) : Prop :=
  ∃ T, MeromorphicPair K P Q σ T ∧ ∃ U : Set Λ, IsOpen U ∧
    (∀ᶠ j in atTop, path j ∈ U) ∧ ∀ p ∈ U, P.Realizes Q (σ p) ν (T p)

/-- Full-domain rationality for compatible quotient measures on an open
character region containing all sufficiently late twists of the path. -/
def AdmitsAlong (path : ℕ → Λ) : Prop :=
  ∀ (closed : IsClosed (Q.P : Set G)) (proj : Continuous Q.split.projection)
    (iw : ∀ g : G, ∃ p : Q.P, ∃ k : K, g = (p : G) * (k : G))
    (vol : Measure (QuotientSpace (U := A.D.N) Q.N))
    (mu : Measure Q.N) (muI : Measure (A.D.N.subgroupOf Q.N))
    [IsHaarMeasure mu] [mu.Regular] [IsMulRightInvariant mu]
    [IsHaarMeasure muI] [muI.Regular] [IsMulRightInvariant muI]
    (compat : IsCompatible (A.D.N.subgroupOf Q.N) mu muI vol),
    ∃ Ω : Set (unramifiedCharacters A.ν), IsOpen Ω ∧ (∀ᶠ j in atTop, A.χ (path j) ∈ Ω) ∧
      FullRegion A.D.split A.D.closed Q.split Q.closed K A.compact A.closed closed
        A.iwasawa iw A.projection proj vol mu muI compat A.closedLevi A.A A.ν A.continuous Ω

variable {A} {B : Series.{g,r,0} (Parameters b k) K}

private theorem alongChange (J : A.WeylChange B) (ent : A.EntireTwists)
    (cov : CoveredPair A.D.toLevi J.w.pullback) (m : ℝ≥0) (hm : m ≠ 0)
    (path : ℕ → Λ) (reg : A.AdmitsAlong J.w.pullback path) :
    MixedEntryAlong K.toSubgroup A.D.toLevi J.w.pullback A.mixedRep
      (volumes A.compact (fun _ _ => m) A.D.toLevi J.w.pullback) path := by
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
  obtain ⟨Ω,ho,tail,R⟩ := reg J.closed J.projection J.iwasawa vol mu muI compat
  obtain ⟨j,hj⟩ := tail.exists
  have hU := ho.preimage (ent.continuous A.closedLevi)
  have hx : ∀ᶠ p in 𝓝 (path j), A.χ p ∈ Ω := hU.mem_nhds hj
  let I := IntegralData.ofFull J ent (path j) hx R.src R.tgt vol mu muI compat A.closedLevi
    R.sq R.full R.rat 1 1 (fun _ => one_ne_zero)
  have cal : I.Calibrated m (fun _ => 1) := ⟨cov,fun _ => rfl,fun _ _ => div_one (1 : ℂ)⟩
  have c : ScalarRatio (fun _ : Λ => (1 : ℂ)) :=
    ⟨1,1,analyticOnNhd_const,analyticOnNhd_const,⟨0,one_ne_zero⟩,⟨0,one_ne_zero⟩,
      fun _ _ _ => (div_one (1 : ℂ)).symm⟩
  obtain ⟨mer,raw⟩ := cal.raw_first c
  refine ⟨_,mer,A.χ ⁻¹' Ω,hU,tail,?_⟩
  intro p hp
  rw [volumes_eq A.compact _ cov]
  exact raw p hp

variable (A)
local notation "w₀" => A.D.toLevi.directLift Q

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem ray_eq : (w₀).pullback = Q :=
  (w₀).transports_pullback.inj (A.D.toLevi.direct_transports Q)

variable (closed : IsClosed (Q.P : Set G)) (proj : Continuous Q.split.projection)
  (iw : ∀ g : G, ∃ p : Q.P, ∃ k : K, g = (p : G) * (k : G))

private def rayTarget : Series.{g,r,0} (Parameters b k) K where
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

private def rayChange : A.WeylChange (rayTarget A Q closed proj iw) where
  w := w₀
  closed := by
    change IsClosed ((w₀).pullback.P : Set G)
    rwa [ray_eq A Q]
  projection := by
    change Continuous (w₀).pullback.split.projection
    rwa [ray_eq A Q]
  iwasawa := by
    change ∀ g : G, ∃ p : (w₀).pullback.P, ∃ k : K, g = (p : G) * (k : G)
    rwa [ray_eq A Q]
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
/-- For the identity lift the continuation has the prescribed compact
orbit mass on the whole open character preimage, including the tail. -/
theorem entryAlong (ent : A.EntireTwists) (cov : CoveredPair A.D.toLevi Q)
    (m : ℝ≥0) (hm : m ≠ 0) (path : ℕ → Λ) (reg : A.AdmitsAlong Q path) :
    MixedEntryAlong K.toSubgroup A.D.toLevi Q A.mixedRep
      (volumes A.compact (fun _ _ => m) A.D.toLevi Q) path := by
  have h : (rayChange A Q closed proj iw).w.pullback = Q := ray_eq A Q
  rw [← h] at cov reg ⊢
  exact alongChange (rayChange A Q closed proj iw) ent cov m hm path reg

end Langlands.Endoscopy.CoTempered.MainDiagram.Series
