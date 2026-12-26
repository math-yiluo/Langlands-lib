import Langlands.Stabilization.Geometric.LocalAuxiliaryGerms
import Langlands.Stabilization.Local.Weighted.GermConsequencesProof
import Langlands.Endoscopy.SimultaneousTransfer.StrongDensity
import Langlands.Endoscopy.SimultaneousTransfer.StableLocal

/-! # Support of the transpose of a local Levi transfer -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
  {e : LocalWeightedDatum M (WeilAt F)}

/-- A continuous map on semisimple parameters, compatible with the geometric
norm relation on the regular matching locus. The target parameter is read
downstairs from the test point on the auxiliary extension. -/
structure TransferParameters (e : LocalWeightedDatum M (WeilAt F))
    (P : StableClassParameter M) (Q : StableFibres e.Y) where
  norm : Q.T → P.T
  continuous : Continuous norm
  matching : ∀ (r : e.pair.N.rows e.Y.E) (p : Regular M.α),
    p.val ∈ e.pair.N.locus e.Y.E r.val →
    P.P.value p.val = norm (Q.Q.value (e.Y.E.project r.val.val))

namespace TransferParameters

variable {P : StableClassParameter M} {Q : StableFibres e.Y}
  (H : TransferParameters e P Q)

/-- The support of a matching row consists only of representatives in the
matching locus, independently of the transfer factors and measure weights. -/
theorem invariants : MatchedInvariants e.pair.rows (sourceTests M.d P.P).index
    (stableTests e.Y.s Q.Q).index H.norm := by
  classical
  intro r p hp
  let R := NormData.consistent (e.pair.reps r)
  have hmem : p ∈ R.reps := by
    by_contra h
    apply Finsupp.mem_support_iff.mp hp
    change e.pair.A.coeff r.val R p = 0
    unfold Factors.coeff
    erw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun k hk => Finsupp.single_eq_of_ne (by rintro rfl; exact h hk)
  exact H.matching r p (R.classes.mem ⟨p, hmem⟩)


/-- Clopen localization commutes with transfer on the full stable quotient. -/
theorem project {U : Set P.T} (hu : IsClopen U) (x : M.tests.Q) :
    e.transfer ((sourceTests M.d P.P).project hu x) =
      (stableTests e.Y.s Q.Q).project (hu.preimage H.continuous) (e.transfer x) := by
  classical
  have hd : e.pair.rows.Determines := e.pair.A.determines M.d e.Y.s
    (fun r => NormData.consistent (e.pair.reps r)) stableLocal strongDensity e.Y.coherent e.Y.tori
  apply hd.eq_of_eval_eq
  intro r
  rw [ClopenTests.eval_project]
  have he (y : M.tests.Q) : e.Y.tests.eval r.val (e.transfer y) =
      ∑ i ∈ (e.pair.rows.coeff r).support, e.pair.rows.coeff r i * M.tests.eval i y := by
    change e.transfer.dualMap (e.Y.tests.eval r.val) y = _
    rw [dualMap_eval e.matchesTests r, LinearMap.sum_apply]
    rfl
  rw [he, he]
  split
  · next hr =>
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ClopenTests.eval_project, ite_eq_left (by rw [H.invariants r i hi]; exact hr)]
  · next hr =>
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [ClopenTests.eval_project, ite_eq_right (by rw [H.invariants r i hi]; exact hr), mul_zero]

/-- An auxiliary distribution over a single parameter transfers to a source
distribution over its image. This also applies to auxiliary evaluations
outside the strongly ambient-regular matching locus. -/
theorem geometricAt_map (c : Q.T) :
    (geometricAt e.Y.tests (classFilter (stableTests e.Y.s Q.Q).index c)).map e.transfer.dualMap ≤
      geometricAt M.tests (classFilter (sourceTests M.d P.P).index (H.norm c)) := by
  classical
  rintro _ ⟨δ, hδ, rfl⟩
  rw [geometricAt, Submodule.mem_dualAnnihilator]
  intro x hx
  change δ (e.transfer x) = 0
  apply (Submodule.mem_dualAnnihilator δ).mp hδ
  obtain ⟨W, hw, ho, hc⟩ := mem_nhds_iff.mp (eventually_comap.mp hx)
  obtain ⟨U, hu, hcu, huw⟩ := exists_isClopen_mem_of_isOpen ho hc
  have hz : (sourceTests M.d P.P).project hu x = 0 := by
    apply (orbitalQuotient M.tests).2
    intro i
    rw [ClopenTests.eval_project, map_zero]
    split
    · next hi => exact hw (huw hi) i rfl
    · rfl
  have htr := H.project hu x
  rw [hz, map_zero] at htr
  apply eventually_comap.mpr
  filter_upwards [H.continuous.continuousAt (hu.isOpen.mem_nhds hcu)] with y hy i hi
  have he := (stableTests e.Y.s Q.Q).eval_project (hu.preimage H.continuous) (e.transfer x) i
  rw [← htr, map_zero, ite_eq_left (by rw [hi]; exact hy)] at he
  exact he.symm

/-- The near-classes filter controls entire subspaces of distributions. -/
theorem tendsto (C : Set Q.T) :
    Tendsto e.transfer.dualMap (nearClasses e.Y.tests (stableTests e.Y.s Q.Q).index C)
      (nearClasses M.tests (sourceTests M.d P.P).index (H.norm '' C)) := by
  intro S hS
  obtain ⟨U, hu, hus⟩ := (mem_nearClasses _ _ _ _).mp hS
  have hv : H.norm ⁻¹' U ∈ 𝓝ˢ C := by
    rw [mem_nhdsSet_iff_forall] at hu ⊢
    exact fun c hc => H.continuous.continuousAt (hu _ ⟨c, hc, rfl⟩)
  have hm : supportedOn e.Y.tests (stableTests e.Y.s Q.Q).index (H.norm ⁻¹' U) ≤
      (supportedOn M.tests (sourceTests M.d P.P).index U).comap e.transfer.dualMap := by
    refine iSup_le fun c => Submodule.map_le_iff_le_comap.mp ?_
    exact (H.geometricAt_map c.val).trans (le_iSup
      (fun u : U => geometricAt M.tests (classFilter (sourceTests M.d P.P).index u.val))
      ⟨H.norm c.val, c.property⟩)
  exact mem_map.mpr ((mem_nearClasses _ _ _ _).mpr ⟨_, hv, fun _ h => hus (hm h)⟩)

/-- The regular-row support condition on the common locus follows without
requiring it to consist of matching rows. -/
theorem tendsto_common {V : StableSpace F} (A : TargetLevi V e.Y)
    (D : AuxiliaryCentre e.Y) (U : GermCentre M) (B : TransferParameters e U.param D.fibres)
    (h : B.norm D.c = U.c) :
    Tendsto (fun r => e.transfer.dualMap (e.Y.tests.eval r))
      (D.common A) (nearClasses M.tests U.index {U.c}) := by
  have ht := B.tendsto {D.c}
  rw [Set.image_singleton, h] at ht
  exact ht.comp ((regular_tendsto_nearClasses _ _ _).mono_left inf_le_left)

end TransferParameters

#check TransferParameters

end Langlands.Stabilization.Geometric
