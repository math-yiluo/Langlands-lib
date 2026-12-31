import Langlands.Stabilization.Geometric.LocalPrincipalRows
import Langlands.Stabilization.Geometric.LocalPrincipalSlice
import Langlands.Stabilization.Ordinary.Local.InvariantGermRecursion
import Langlands.Stabilization.Ordinary.Local.StableGermExpansion

/-! # Noncentral principal germs from regular stable coverage -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Filter Topology
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private RegularStablePatch.index_eq from Langlands.Stabilization.Geometric.LocalStableSlice

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M Y R : SourceSpace F}
  {L : SourceLevi X M} {N : SourceLevi Y R} {D : GermCentre M} {A : GermCentre R}

section Cover
variable {m : StableSource M} {r : StableSource R}
  {P : StableCentralizerSlice D A m r} {c : M.tests.Q →ₗ[ℂ] R.tests.Q}

/-- Common regularity is reflected by the slice over a neighbourhood
of the centralizer parameter. -/
def ReflectsRegular (P : StableCentralizerSlice D A m r)
    (L : SourceLevi X M) (N : SourceLevi Y R) : Prop :=
  ∀ᶠ b in 𝓝 A.c, ∀ p : P.S.locus, A.index p.val = b →
    P.S.ambient p ∈ L.L.regular → p.val ∈ N.L.regular

omit [CharZero F] in
theorem RegularStablePatch.reflects (W : RegularStablePatch P L N) :
    ReflectsRegular P L N := by
  filter_upwards [W.nhds] with b hb p hp
  exact W.regular p (hp.symm ▸ hb)

theorem stable_cover_mem (hc : P.Realizes c) (cov : P.Covers) (reg : ReflectsRegular P L N)
    {H : Submodule ℂ (Dist R.tests)}
    (hs : ∀ᶠ i in sourceRegularNear N A, (sourceStableRow r i).val ∈ H) :
    ∀ᶠ i in sourceRegularNear L D, (sourceStableRow m i).val ∈ H.map c.dualMap := by
  classical
  erw [sourceRegularNear, eventually_inf_principal, regularNear_singleton] at hs
  have hv := (eventually_comap.mp hs).and reg
  apply eventually_inf_principal.mpr
  filter_upwards [cov _ hv] with i hi hreg
  by_cases hz : (sourceStableRow m i).val = 0
  · rw [hz]
    exact Submodule.zero_mem _
  obtain ⟨p, hp, u, hu⟩ := hi
  have he : D.index i = D.index (P.S.ambient p) :=
    RegularStablePatch.index_eq hz (u := u) hu
  have hconj := (D.param.classes i.val (P.S.ambient p).val
    (M.D.model i).semisimple (M.D.model (P.S.ambient p)).semisimple).mp he
  have hr := ((L.L.corresponds_regular ⟨i,hreg⟩).image (P.S.ambient p).val
    ⟨(P.S.ambient p).property, hconj⟩).1
  have hm := hp.1 p.val rfl (hp.2 p rfl hr)
  let a := (u : ℂ) / (P.weight p : ℂ)
  refine ⟨a • (sourceStableRow r p.val).val, H.smul_mem a hm, ?_⟩
  refine LinearMap.ext fun f => ?_
  change a * stableRow R.tests (sourceRows R r) p.val (c f) =
    stableRow M.tests (sourceRows M m) i f
  rw [hc f p, hu, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
    div_mul_cancel₀ _ (P.weight p).ne_zero]

/-- Each lower neighbourhood may use its own lifts of the regular rows. -/
theorem tendsto_stable_cover (hc : P.Realizes c) (cov : P.Covers) (reg : ReflectsRegular P L N)
    (ht : Tendsto R.tests.eval (sourceRegularNear N A) (A.near (equisingularSupport N))) :
    Tendsto (fun i => (sourceStableRow m i).val) (sourceRegularNear L D)
      (Filter.map c.dualMap (A.near (stableEquisingularSupport N r))) := by
  let H := stableEquisingularSupport N r
  have hs := tendsto_sourceStableRow r ht
  intro S hS
  have h : ∀ᶠ x in A.near H, c.dualMap x ∈ S := hS
  obtain ⟨V,hv,he⟩ := (mem_nearClasses R.tests A.index {A.c} _).mp (eventually_inf_principal.mp h)
  have hm : ∀ᶠ x in A.near H, x ∈ supportedOn R.tests A.index V ⊓ H := by
    have hn : ∀ᶠ x in nearClasses R.tests A.index {A.c}, x ∈ supportedOn R.tests A.index V :=
      (mem_nearClasses R.tests A.index {A.c} _).mpr ⟨V, hv, Subset.rfl⟩
    exact (hn.filter_mono inf_le_left).and (A.eventually_mem H)
  refine (stable_cover_mem hc cov reg (hs.eventually hm)).mono ?_
  rintro i ⟨x,hx,hxi⟩
  change (sourceStableRow m i).val ∈ S
  rw [← hxi]
  exact he hx.1 hx.2

end Cover

namespace PrincipalGermRows

variable {t : LocalTriplet X} {v : LocalTriplet Y} {S : StableInputs t L} {C : StableInputs v N}
  {B : GermCentre Y} {U : GermCentre X} {Z J : Type} (T : TranslatedUnipotent X Z J)
  (W : StableGermSlice S C D U A B) {P : StabilityDomain} {Q : StableGermDomain}
  {H : Type} [Fintype H] {m : H → StableGermTerm P Q S D} {b : LocalSystemB X}

/-- Only stable output on the centralizer image is needed for the regular rows. -/
def of_cover (cov : W.P.Covers) (reg : ReflectsRegular W.P L N)
    (regular : RegularEquisingularStatement)
    {s : Dist M.tests →ₗ[ℂ] Dist X.tests} (exp : PrincipalExpansion S b D U m s)
    (supp : ∀ᶠ x in W.near,
      s (W.r.dualMap x) ∈ stableSourceOver X S.ambient (U.param.fibre U.c)) :
    PrincipalGermRows T S b P Q D := by
  refine ⟨U, H, m, s, exp, ?_⟩
  have ht := tendsto_stable_cover W.input cov reg ((regular F Y R N).2 A)
  have he : ∀ᶠ δ in Filter.map W.r.dualMap W.near,
      s δ ∈ stableSourceOver X S.ambient (U.param.fibre U.c) := supp
  filter_upwards [ht.eventually he] with i hi
  exact Submodule.mem_sup_left hi.2

set_option maxHeartbeats 1200000 in
/-- Construct both the principal expansion and its regular top constraint
from a common raw expansion and the lower germ data. -/
def of_noncentral (recursion : InvariantGermRecursionStatement)
    (stable : StableGermExpansionStatement) (descent : NoncentralStableGermDescent)
    (regular : RegularEquisingularStatement)
    (cov : W.P.Covers) (reg : ReflectsRegular W.P L N)
    (ih : OnPriorTriplets (StabilityAssertion P) t.kind t.dimSC)
    (dev : OnPriorTriplets (StableDevelopments P Q) t.kind t.dimSC)
    (q : Dist R.tests →ₗ[ℂ] Dist Y.tests)
    (lower : W.same → N.L.chart.j 1 = 1 ∧ TripletPrior v.kind v.dimSC t.kind t.dimSC ∧
      ∃ z, Q C z A B q)
    (b : LocalSystemB X)
    (K : ∀ k : (S.invariant b).Λ, InvariantInputs ((S.invariant b).levis k).upper)
    (u : ∀ k : (S.invariant b).Λ, Dist M.tests →ₗ[ℂ] sourceGeom ((S.invariant b).levis k).Y)
    (g : Dist M.tests →ₗ[ℂ] Dist X.tests)
    (raw : RawOrbitalExpansion (S.invariant b) D K u U g)
    (recL : LowerGermRecursion (S.invariant b) D K u)
    (R' h : ∀ j, Dist M.tests →ₗ[ℂ] Dist (S.E.target j).Y.tests)
    (E : EllipticGermDescent (S.invariant b) D U W.near W.r.dualMap
      (StableGermSlice.weight S) (W.rows h q))
    (same : E.same ↔ W.same) (red : E.Reduction)
    (proper : ∀ y k, (E.W y).Proper k (K k) (u k))
    (m : H → StableGermTerm P Q S D)
    (Λ : SystemDomain) (cmp : ∀ j, ComparisonInputsB t (m j).levi.upper)
    (k : ∀ j, Dist M.tests →ₗ[ℂ] Dist (m j).levi.Y.tests)
    (ihc : LocalInductionHypotheses Λ.assertion t L)
    (rows : ∀ j, Λ (cmp j) ∧ (cmp j).inner = (m j).rows)
    (middle : invariantProperTerms (S.invariant b) K u =ᶠ[D.near (equisingularSupport L)]
      ((S.invariant b).integral.comp D.ordinary +
        ∑ j, ((m j).rows.invariant b).integral.comp (k j) : Dist M.tests →ₗ[ℂ] Dist X.tests))
    (charts : TargetGermCharts U S.E.entry (D.near (stableEquisingularSupport L S.levi))
      (fun j => (S.lower b j).exists_extend.choose) R' h)
    (fibres : StableProperGermFibres b m cmp k R') :
    PrincipalGermRows T S b P Q D := by
  have hq (hw : W.same) : StableGermValues C A B q := by
    obtain ⟨ho,prior,z,hz⟩ := lower hw
    exact prior_stable_germs_of_stability ih dev v prior N C z A B q
      ((slice_contains_iff W).mpr ho) hz
  have hi := ((recursion F X M L (S.invariant b) D U K u recL g).2
    (∑ j, ((m j).rows.invariant b).integral.comp (k j)) middle).mp raw
  have hs := (stable F X M t L D U S b Λ P Q H m cmp k g R' h ihc rows hi charts fibres).1
  let s := stableWeighted (fun j => (S.E.entry j).entry) g h
  have hd := (descent W b K u g h q E same red proper raw hq).2.2 s
    Filter.EventuallyEq.rfl
  exact of_cover T W cov reg regular (m := m) (s := s) hs (hd.mono fun _ hx => hx.1)

end PrincipalGermRows

end Langlands.Stabilization.Geometric
