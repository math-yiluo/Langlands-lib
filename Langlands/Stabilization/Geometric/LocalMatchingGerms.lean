import Langlands.Stabilization.Geometric.LocalSourceGerms
import Langlands.Stabilization.Geometric.LocalIndividualGerms
import Langlands.Stabilization.Geometric.LocalTransferSupport
import Langlands.Stabilization.Geometric.LocalAuxiliaryCuspidal
import Langlands.Endoscopy.SimultaneousTransfer.CommonDensity
import Langlands.Endoscopy.SimultaneousTransfer.LeviForward

/-! Transfer of the source cancellation formula on the common matching locus. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {V Y : StableSpace F}

/-- A pair of norm charts compatible with the Levi embeddings. -/
structure MatchingLevi (L : SourceLevi X M) (e : LocalWeightedDatum M (WeilAt F))
    (A : TargetLevi V e.Y) where
  N : NormData X.α V.θ
  forward : LeviMatching.Forward L.L A.W.down N e.pair.N
  stable : e.pair.N.GaloisStable

namespace MatchingLevi

variable {e : LocalWeightedDatum M (WeilAt F)} {A : TargetLevi V e.Y} (B : MatchingLevi L e A)

abbrev points := A.W.commonRows B.N e.pair.N

theorem dense : Dense B.points :=
  commonDensity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X.D.reductive M.D.reductive
    X.D.finiteOrder M.D.finiteOrder

/-- Every source term of the transfer row is regular in the ambient source. -/
theorem regular (r : B.points) (p : M.tests.Index)
    (hp : p ∈ (e.pair.rows.coeff ⟨r.val, r.property.1⟩).support) : p ∈ L.L.regular := by
  let s : e.pair.N.rows e.Y.E := ⟨r.val, r.property.1⟩
  let R := NormData.consistent (e.pair.reps s)
  have mem : p ∈ R.reps := by
    by_contra h
    apply Finsupp.mem_support_iff.mp hp
    change e.pair.A.coeff r.val R p = 0
    unfold Factors.coeff
    erw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun k hk => Finsupp.single_eq_of_ne (by rintro rfl; exact h hk)
  obtain ⟨hr, ha⟩ := r.property.2
  have cor := B.forward.classes B.stable (W := A.W) ⟨r.val, hr⟩ r.property.1 ha
  exact (cor.image p.val (R.classes.mem ⟨p, mem⟩)).2.1

abbrev near (D : AuxiliaryCentre e.Y) := regularNear e.Y.tests D.index {D.c} ⊓ 𝓟 B.points

/-- Pull a regular germ condition through the matching relation. The
    neighbourhood works simultaneously for all terms of each transfer row. -/
theorem eventually_source (D : AuxiliaryCentre e.Y) (U : GermCentre M)
    (n : TransferParameters e U.param D.fibres) (hn : n.norm D.c = U.c)
    {P : M.tests.Index → Prop} (h : ∀ᶠ p in sourceRegularNear L U, P p) :
    ∀ᶠ r in regularNear e.Y.tests D.index {D.c}, ∀ hr : r ∈ B.points,
      ∀ p ∈ (e.pair.rows.coeff ⟨r, hr.1⟩).support, P p := by
  have hs := eventually_inf_principal.mp h
  rw [regularNear_singleton] at hs ⊢
  apply eventually_comap.mpr
  have ht : Tendsto n.norm (𝓝 D.c) (𝓝 U.c) := hn ▸ n.continuous.continuousAt
  filter_upwards [ht.eventually (eventually_comap.mp hs)] with c hc r hrc hr p hp
  exact hc p ((n.invariants ⟨r, hr.1⟩ p hp).trans (congrArg n.norm hrc))
    (B.regular ⟨r, hr⟩ p hp)

theorem transfer_regular (D : AuxiliaryCentre e.Y) (U : GermCentre M)
    (n : TransferParameters e U.param D.fibres) (hn : n.norm D.c = U.c)
    (l : Module.Dual ℂ (Dist M.tests)) (u : M.tests.Q)
    (h : ∀ᶠ p in sourceRegularNear L U, M.tests.eval p u = l (M.tests.eval p)) :
    ∀ᶠ r in B.near D,
      e.Y.tests.eval r (e.transfer u) = l (e.transfer.dualMap (e.Y.tests.eval r)) := by
  apply eventually_inf_principal.mpr
  filter_upwards [B.eventually_source D U n hn h] with r hr hr'
  let s : e.pair.rows.regular := ⟨r, hr'.1⟩
  change e.transfer.dualMap (e.Y.tests.eval s.val) u =
    l (e.transfer.dualMap (e.Y.tests.eval s.val))
  rw [dualMap_eval e.matchesTests s, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [LinearMap.smul_apply, map_smul, hr hr' p hp]

end MatchingLevi

variable {C : ComparisonInputs t L} {i : C.E.Idx} {A : TargetLevi V (C.E.levi i).Y}
  (B : MatchingLevi L (C.E.levi i) A)
  (D : AuxiliaryCentre (C.E.levi i).Y) (U : GermCentre M)
  (n : TransferParameters (C.E.levi i) U.param D.fibres) (hn : n.norm D.c = U.c)

include hn in
theorem MatchingLevi.individual_regular (f : X.tests.Q) (u : M.tests.Q)
    (hu : ∀ᶠ p in sourceRegularNear L U, M.tests.eval p u = weightedDefect C (M.tests.eval p) f) :
    ∀ᶠ r in B.near D, (C.E.levi i).Y.tests.eval r (-(C.E.levi i).transfer u) =
      individualDifference C i ((C.E.levi i).Y.tests.eval r) f := by
  let l := (Module.Dual.eval ℂ X.tests.Q f).comp (weightedDefect C)
  filter_upwards [B.transfer_regular D U n hn l u hu] with r hr
  rw [map_neg, hr, individualDifference_eq C i (AuxiliaryHeight.eval_mem_stableGeom D.fibres r)]
  rfl

variable {P : ComparisonDomain} {Q : GermPairDomain} {J : Type} [Fintype J]
  {W : GermCentre X} {m : J → GermPairTerm P Q t L U}
  {gE g : Dist M.tests →ₗ[ℂ] Dist X.tests}

include hn in
theorem MatchingLevi.exists_individual_germ
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L) (ig : PriorSourceGerms Q t)
    (ht : Tendsto M.tests.eval (sourceRegularNear L U) (U.near (equisingularSupport L)))
    (hp : PairedGermExpansion C W m gE g) :
    ∃ a : X.tests.Q →ₗ[ℂ] (C.E.levi i).Y.tests.Q,
      (∀ f, ∀ δ ∈ D.distributions, δ (a f) = individualDifference C i δ f) ∧
      ∀ f, SourceTopTerms Q t L U W gE g f →
        ∀ᶠ r in B.near D, (C.E.levi i).Y.tests.eval r (a f) =
          individualDifference C i ((C.E.levi i).Y.tests.eval r) f := by
  obtain ⟨u, hs, hr⟩ := exists_source_local_epsilon ih ig ht hp
  refine ⟨-((C.E.levi i).transfer.comp u), fun f δ hδ => ?_, fun f hf => ?_⟩
  · exact individualDifference_transfer (C := C) (i := i) A D U
      (TransferParameters.tendsto_common A D U n hn) f (u f) (hs f) hδ
  · exact B.individual_regular D U n hn f (u f) (hr f hf)

include hn in
/-- The surviving Shalika term on the common matching locus, obtained
    without assuming a stable weighted germ expansion. -/
theorem MatchingLevi.individual_shalika
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L) (ig : PriorSourceGerms Q t)
    (ht : Tendsto M.tests.eval (sourceRegularNear L U) (U.near (equisingularSupport L)))
    (hp : PairedGermExpansion C W m gE g)
    (f : X.tests.Q) (hf : SourceTopTerms Q t L U W gE g f) :
    ∀ᶠ r in B.near D, individualDifference C i ((C.E.levi i).Y.tests.eval r) f =
      individualDifference C i (D.projection ((C.E.levi i).Y.tests.eval r)) f := by
  obtain ⟨a, hs, hr⟩ := B.exists_individual_germ D U n hn ih ig ht hp
  have hle : B.near D ≤ D.common A :=
    inf_le_inf_left _ (principal_mono.mpr fun _ h => h.2.choose)
  filter_upwards [hr f hf, ((D.projection_isGerm A).2 (a f)).filter_mono hle] with r h₁ h₂
  exact h₁.symm.trans (h₂.symm.trans (hs f _ (D.projection_mem _)))

end Langlands.Stabilization.Geometric
