import Langlands.Stabilization.Geometric.LocalOrdinaryRows
import Langlands.Stabilization.Geometric.LocalMatchingGerms
import Langlands.Stabilization.Geometric.LocalDenseGerms

/-! # Individual supplementary germs from comparison rows at the norm -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted Ordinary.Local
open AuxiliaryHeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [CharZero k] {X M : SourceSpace k}
  {L : SourceLevi X M} {V : StableSpace k}
  {B : Type} [AddCommGroup B] {D : SourceHeight M}

namespace TransferParameters

variable {e : LocalWeightedDatum M (WeilAt k)} {H : AuxiliaryHeight e.Y B}
  {A : TargetLevi V e.Y} (n : TransferParameters e D.param H.fibres)

/-- A norm in the closure of the parameters of ambient-regular source
points has an occupied semisimple fibre. -/
def OccupiedLimits (L : SourceLevi X M) : Prop :=
  ∀ c, n.norm c ∈ closure (D.parameter.index '' L.L.regular) →
    (D.param.fibre (n.norm c)).Nonempty

theorem occupiedLimits_of_closed
    (h : IsClosed {a | (D.param.fibre a).Nonempty}) : n.OccupiedLimits L := by
  intro c hc
  refine closure_minimal ?_ h hc
  rintro _ ⟨p, _, rfl⟩
  exact D.occupied p.val

theorem source_representative (lim : n.OccupiedLimits L)
    {S : Submodule ℂ X.tests.Q} {I : Dist M.tests →ₗ[ℂ] Dist X.tests}
    (g : D.ordinary.Germs L (S.subtype.dualMap.comp I))
    (f : S) (c : H.fibres.T) :
    ∃ x : M.tests.Q,
      (∀ δ ∈ D.parameter.supported {n.norm c}, δ x = I δ f.val) ∧
      ∀ᶠ p in classFilter D.parameter.index (n.norm c),
        p ∈ L.L.regular → M.tests.eval p x = I (M.tests.eval p) f.val := by
  by_cases h : (D.param.fibre (n.norm c)).Nonempty
  · let a : D.Occupied := ⟨_, h⟩
    obtain ⟨x, hx, hr⟩ := g f a
    refine ⟨x, fun δ hd => ?_, ?_⟩
    · rw [D.supported a] at hd
      exact hx δ (by rw [SourceHeight.Evaluations.ordinary_dual]; exact Submodule.mem_top) hd
    · have he := eventually_inf_principal.mp hr
      rw [regularNear_singleton] at he
      exact he
  · refine ⟨0, fun δ hd => ?_, ?_⟩
    · rw [D.supported_empty h hd]
      simp
    · have hn : n.norm c ∉ closure (D.parameter.index '' L.L.regular) :=
        fun hc => h (lim c hc)
      apply eventually_comap.mpr
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with a ha p hp hreg
      exact (ha (subset_closure ⟨p, hreg, hp⟩)).elim

/-- Agreement near the norm pulls back along the whole transfer row,
including rows with empty support. -/
theorem transfer_near (N : MatchingLevi L e A) (c : H.fibres.T)
    (l : Module.Dual ℂ (Dist M.tests)) (x : M.tests.Q)
    (h : ∀ᶠ p in classFilter D.parameter.index (n.norm c),
      p ∈ L.L.regular → M.tests.eval p x = l (M.tests.eval p)) :
    ∀ᶠ r in classFilter H.parameter.index c, r ∈ N.points →
      e.Y.tests.eval r (e.transfer x) = l (e.transfer.dualMap (e.Y.tests.eval r)) := by
  apply eventually_comap.mpr
  have ht : Tendsto n.norm (𝓝 c) (𝓝 (n.norm c)) := n.continuous.continuousAt
  filter_upwards [ht.eventually (eventually_comap.mp h)] with a ha r hr hN
  let s : e.pair.rows.regular := ⟨r, hN.1⟩
  change e.transfer.dualMap (e.Y.tests.eval s.val) x = l (e.transfer.dualMap (e.Y.tests.eval s.val))
  rw [dualMap_eval e.matchesTests s, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have he := ha p ((n.invariants s p hp).trans (congrArg n.norm hr)) (N.regular ⟨r,hN⟩ p hp)
  rw [LinearMap.smul_apply, map_smul, he]

end TransferParameters

/-- With finite-dimensional local test quotients, reduction to the
Shalika term is equivalent to the existence of full local representatives. -/
theorem AuxiliaryHeight.expansion_iff_germsOn_univ {Y : StableSpace k}
    (H : AuxiliaryHeight Y B) (A : TargetLevi V Y)
    (fin : ∀ c, FiniteDimensional ℂ (LocalTests Y.tests (regularNear Y.tests H.parameter.index {c})))
    (S : Submodule ℂ X.tests.Q) (I : Dist Y.tests →ₗ[ℂ] Dist X.tests) :
    H.Expansion A fin S I ↔ H.GermsOn S I univ := by
  refine ⟨fun h => H.germsOn_univ S I (separates_common A)
    (H.germsOn_of_expansion S I A fin h), ?_⟩
  intro g f c
  let U := H.centre fin c
  obtain ⟨x, hx, hr⟩ := g f c
  have hs : ∀ δ ∈ U.distributions, δ x = I δ f.val := by
    rw [U.distributions_eq, regularNear_singleton]
    exact hx
  have he : ∀ᶠ p in U.common A, Y.tests.eval p x = I (Y.tests.eval p) f.val := by
    apply Eventually.filter_mono inf_le_left
    rw [regularNear_singleton]
    exact hr.mono fun p hp => hp (mem_univ p)
  filter_upwards [he, (U.singular_iff A I f.val x).mp hs] with p hp hq
  exact hp.symm.trans hq

namespace MatchingLevi

variable {t : LocalTriplet X} {C : ComparisonInputs t L} {i : C.E.Idx}
  {H : AuxiliaryHeight (C.E.levi i).Y B} {A : TargetLevi V (C.E.levi i).Y}
  (N : MatchingLevi L (C.E.levi i) A)
  (n : TransferParameters (C.E.levi i) D.param H.fibres)

include N in
theorem germs_of_comparison (lim : n.OccupiedLimits L)
    {S : Submodule ℂ X.tests.Q}
    (g : D.ordinary.Germs L (S.subtype.dualMap.comp (weightedDefect C))) :
    H.GermsOn S (individualDifference C i) univ := by
  refine H.germsOn_univ S _ (separates_of_dense N.dense) ?_
  intro f c
  obtain ⟨x, hx, hr⟩ := n.source_representative lim g f c
  let e := C.E.levi i
  refine ⟨-(e.transfer x), fun δ hd => ?_, ?_⟩
  · have hf : FiniteOrbits (rationalTwist e.Y.θ) (H.fibres.Q.value ⁻¹' {c}) :=
      H.fibres.jordan.finiteOrbits (H.fibres.reps c) fun s h => by simp [h]
    have hs : δ ∈ stableGeom e.Y := by
      apply stable_supported_le e.Y H.fibres.Q hf
      rw [H.parameter.supported_eq_sum (finite_singleton c), iSup_singleton]
      exact hd
    have hm : e.transfer.dualMap δ ∈ D.parameter.supported {n.norm c} := by
      rw [D.parameter.supported_eq_sum (finite_singleton _), iSup_singleton]
      exact n.geometricAt_map c ⟨δ, hd, rfl⟩
    rw [map_neg, individualDifference_eq C i hs, LinearMap.neg_apply]
    exact congrArg Neg.neg (hx _ hm)
  · let l := (Module.Dual.eval ℂ X.tests.Q f.val).comp (weightedDefect C)
    filter_upwards [n.transfer_near N c l x hr] with r he hN
    rw [map_neg, he hN, individualDifference_eq C i (eval_mem_stableGeom H.fibres r)]
    rfl

include N in
/-- The ordinary paired expansions and their top term tests suffice on
the compact parabolic kernel. -/
theorem germs_of_rows {Z J : Type} (T : TranslatedUnipotent X Z J)
    {P : ComparisonDomain} {Q : GermPairDomain}
    (lim : n.OccupiedLimits L)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (dev : OnPriorTriplets (PairedDevelopments P Q) t.kind t.dimSC)
    (regular : RegularEquisingularStatement)
    (rows : ∀ c, OrdinaryGermRows T C P Q (D.centre c)) :
    H.GermsOn (T.zeroSpace LinearMap.id) (individualDifference C i) univ := by
  refine N.germs_of_comparison n lim ?_
  refine SourceHeight.Evaluations.ordinary_germs (H := D)
    _ C ih dev (fun c => (regular k X M L).2 (D.centre c)) ?_
  intro c
  let b := rows c
  exact ⟨b.U, b.N, b.finite, b.m, b.gE, b.g, b.expansion, fun f => b.top _ f.property⟩

end MatchingLevi
end Langlands.Stabilization.Geometric
