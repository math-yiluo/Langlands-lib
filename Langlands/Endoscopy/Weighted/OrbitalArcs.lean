import Langlands.Endoscopy.Weighted.PairedComparison

/-! # Matched sequences from ordinary and auxiliary orbital charts -/

noncomputable section
open Filter Topology MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open Langlands.CharZeroLocalField Langlands.LocalField
namespace Langlands.Endoscopy.Weighted.Unramified
open LogGerm OrbitalGerm

universe t v w r e l s k m x y z d
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I J : Type} [Fintype I] [Fintype J]

namespace OrbitalShifts
attribute [local instance] group haar haar'
variable {P : InducedRegular.{t,v,w,t,e,l} F} {H : InducedClasses.{t,v,w,t,e,l,s,k} P}
  [TopologicalSpace P.L.X] [TopologicalSpace P.L.X']
  [IsTopologicalGroup P.L.M'] [MeasurableSpace P.L.M'] [BorelSpace P.L.M']

/-- Each ordinary calculation may have its own exceptional characters.
The common arrangements contain all those used on the respective tori. -/
structure ChartFamily (W : OrbitalShifts.{t,v,w,t,e,l,s,k,d} H I J) where
  roots : Finset (I → ℤ)
  other : P.Y → Finset (J → ℤ)
  within : roots ⊆ W.S
  within' : ∀ n, other n ⊆ W.S'
  ordinary : ChartDescent.{t,v,t,e,s,m,x,y,z} P.R H.ordinary roots W.A.chart P.L.P W.Z
  auxiliary : ∀ n, (W.lift n).Descent.{t,v,t,e,s,k,m,x,y,z} (other n)

namespace ChartFamily
variable [CharZero F] [SecondCountableTopology P.L.M'] [LocallyCompactSpace P.L.M']
  {W : OrbitalShifts.{t,v,w,t,e,l,s,k,d} H I J}
  (C : ChartFamily.{t,v,w,e,l,s,k,m,x,y,z,d} W)

include C in
/-- Retain the matched sequences when building the induced shifts from
translations of point integrals and the separate chart calculations. -/
theorem induced (T : PairedArcs F W.S W.S' W.D) :
    H.Germs ∧ ∃ U : InducedShifts H, Nonempty (PairedArcs F U.S U.S' U.D) := by
  let _ := H.topIndex
  let _ := P.top.t2
  let _ := P.top.lc
  let _ := P.top.sc
  have hM : IsClosed (P.M : Set P.R.G) := by
    rw [P.levi]
    exact Set.isClosed_centralizer _
  let _ : LocallyCompactSpace P.M := hM.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : SecondCountableTopology P.M :=
    hM.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  obtain ⟨a, U, hz, _, hc, src⟩ := W.labels.translations
  have hu := C.ordinary.apply a (by intro t f; rw [← hc, U.pull, hz])
  obtain ⟨A, hA, hcov⟩ := unitDescent_common T.source.separates C.within hu
  obtain ⟨b, _, tgt, cls⟩ := W.M.translations W.B W.presentation W.preserved W.transport
  have aux (n : P.Y) := ((W.lift n).motion (b := b) (fun r j => ⟨cls r j, (tgt r j).2⟩)
    (C.auxiliary n)).common T.target.separates (C.within' n)
  have hc' : Continuous (torusMap (F := F) W.D) := continuous_pi fun j => continuous_eval (W.D j)
  refine ⟨W.classGerms hu.1 (fun n => (aux n).1),
    ⟨I, J, W.S, W.S', W.D, W.restricted, W.card, a, b, W.Z, W.M.z.comp (torusMap W.D),
      W.labels.cont, W.M.cont.comp hc', W.labels.central,
      fun r => W.atlas.diagrams (W.compatible r), src,
      fun r => W.atlas.target (W.compatible r) _ (tgt _), W.M.σ, W.M.continuous, cls,
      W.inner, W.geometricAction, A, hA, hcov, ?_⟩, ⟨T⟩⟩
  intro δ hδ n
  obtain ⟨N⟩ := (aux n).2
  exact (auxiliaryRows.{t,v,t,s}.2 F J W.S' P.B H.C (P.aux n) H.q P.L.ambient (W.rows n) b W.M.σ
    N H.q_cont H.dense H.eval_cont W.M.continuous cls W.M.tendsto δ ((H.mem_stable_iff δ).mpr hδ)).2

include C in
theorem eq_on_pair (T : PairedArcs F W.S W.S' W.D) :
    H.endoscopicUnit = H.transferredUnit ↔
      ∀ j, (P.sums j).endoscopic = (P.sums j).transferred := by
  refine ⟨H.regular_of_eq, fun hr => ?_⟩
  obtain ⟨hg, U, ⟨T'⟩⟩ := C.induced T
  obtain ⟨_, he, ht⟩ := U.common_on_pair hg hr T'
  exact LinearMap.ext fun δ => (he δ).1.symm.trans (ht δ).1

include C in
theorem eq_iff_regular (hs : 5 < residueChar F ∨ ∀ α ∈ W.S, -α ∈ W.S) :
    H.endoscopicUnit = H.transferredUnit ↔
      ∀ j, (P.sums j).endoscopic = (P.sums j).transferred :=
  C.eq_on_pair (W.restricted.pairedArcs ((Nat.add_le_add_right W.card 1).trans_lt
    P.bound.dim_add_one_lt) hs)

include C in
theorem compare (hs : 5 < residueChar F ∨ ∀ α ∈ W.S, -α ∈ W.S)
    (hr : ∀ j, (P.sums j).endoscopic = (P.sums j).transferred)
    (δ : Dist P.B) (hδ : H.stable.OnFiniteOrbits δ) :
    H.ordinary.OnFiniteOrbits (P.L.T.dualMap δ) ∧
      (distributionTower P.tower P.aux).rE P.root P.D.coefficient δ =
        P.R.r (P.L.T.dualMap δ) := by
  let v : geometric P.B (classFilter H.q) := ⟨δ, (H.mem_stable_iff δ).mpr hδ⟩
  exact ⟨(orbitalSupport.{t,v,s}.2.2 P.A H.Y H.p H.ordinary _).mp (H.geometricTransfer v).prop,
    DFunLike.congr_fun ((C.eq_iff_regular hs).mpr hr) v⟩

end ChartFamily
end OrbitalShifts

theorem InducedClasses.chartFamily_iff [CharZero F]
    {ι : Type r} (P : ι → InducedRegular.{t,v,w,t,e,l} F)
    (H : ∀ i, InducedClasses.{t,v,w,t,e,l,s,k} (P i))
    [∀ i, TopologicalSpace (P i).L.X] [∀ i, TopologicalSpace (P i).L.X']
    [∀ i, IsTopologicalGroup (P i).L.M'] [∀ i, MeasurableSpace (P i).L.M']
    [∀ i, BorelSpace (P i).L.M'] [∀ i, SecondCountableTopology (P i).L.M']
    [∀ i, LocallyCompactSpace (P i).L.M']
    (I J : ι → Type) [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (W : ∀ i, OrbitalShifts.{t,v,w,t,e,l,s,k,d} (H i) (I i) (J i))
    (C : ∀ i, OrbitalShifts.ChartFamily.{t,v,w,e,l,s,k,m,x,y,z,d} (W i))
    (hs : ∀ i, 5 < residueChar F ∨ ∀ α ∈ (W i).S, -α ∈ (W i).S) :
    (∀ i, (H i).endoscopicUnit = (H i).transferredUnit) ↔
      RegularSupportIdentity (fun i => (P i).L.rows.regular)
        (fun i j => ((P i).sums j).endoscopic) (fun i j => ((P i).sums j).transferred) :=
  forall_congr' fun i => (C i).eq_iff_regular (hs i)

end Langlands.Endoscopy.Weighted.Unramified
