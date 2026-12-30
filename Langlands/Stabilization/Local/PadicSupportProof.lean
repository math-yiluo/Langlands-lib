import Langlands.Stabilization.Local.PadicSupport
import Langlands.Stabilization.Local.PadicKeyProof

/-! # Localization of the remaining weighted defect after inversion -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.PadicKey
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Weighted Epsilon
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe v w

theorem orbitSupport : OrbitSupport.{v} := by
  intro F _ _ _ _ M B _ _ _ R δ hδ
  obtain ⟨S, hs, h⟩ := sourceGeom_support M R hδ
  rw [(sourceTests M.d R).supported_eq_sum hs] at h
  exact (iSup_le fun c => iSup_le fun _ =>
    le_iSup (fun d : (Set.univ : Set B) => geometricAt M.tests
      (Endoscopy.Weighted.classFilter (sourceTests M.d R).index d.val)) ⟨c, trivial⟩) h

private theorem away_eq {A : Tests.{0,0}} {Y : Type} {Z : Type w} [TopologicalSpace Z]
    (Q : ClopenTests A Y Z) (X : Set Z) : tests00 A Q.index X = Q.away X := by
  simp only [tests00, regularNear, nhdsSet_singleton, ClopenTests.away,
    Endoscopy.Weighted.classFilter]

set_option maxHeartbeats 1200000 in
theorem supportCriterion : SupportCriterion.{v,w} := by
  intro hEval hSource F _ _ _ _ _ G M t L C Z _ _ _ Q X B _ _ _ R P θ q h
  let A := EpsilonSchwartz.leviChart (sourceChart M)
  let ε := epsilon A G.tests q X L.L.regular C.invariant.integral (C.E.integral C.stable)
  obtain ⟨T, ht⟩ := (hEval A (sourceTests M.d R).index P).1
  have hall (f : tests00 G.tests q X) : Agrees C f.val ↔ ∀ δ ∈ sourceGeom M,
      C.E.integral C.stable δ f.val = C.invariant.integral δ f.val := by
    constructor
    · intro hf δ hδ
      have hz : ε f = 0 := by
        symm
        apply h.2.1
        intro i hi
        rw [map_zero]
        exact (sub_eq_zero.mpr (hf ⟨i, hi⟩)).symm
      apply sub_eq_zero.mp
      exact (h.2.2.1 T ht f δ (orbitSupport M R hδ)).symm.trans
        ((congrArg (T δ) hz).trans (map_zero _))
    · intro hf i
      exact hf _ (((hSource M G).1 L).1 (((hSource M G).1 L).2 i))
  let U := sourceTests G.d Q
  have away : tests00 G.tests q X = U.away X := away_eq U X
  have supp (ha : ∀ f : tests00 G.tests q X, Agrees C f.val) : ExceptionalSupport C Q X := by
    intro δ hδ g hg
    have hg' : G.tests.classOf g ∈ tests00 G.tests q X := by
      rw [away]
      exact U.classOf_mem_away hg
    exact sub_eq_zero.mpr ((hall ⟨_, hg'⟩).mp (ha _) δ hδ)
  have equiv (hf : X.Finite) : ExceptionalSupport C Q X ↔ ∀ f : tests00 G.tests q X,
      Agrees C f.val := by
    refine ⟨fun hd f => (hall f).mpr ?_, supp⟩
    intro δ hδ
    have hh := hd δ hδ
    rw [U.supported_eq_annihilator hf, Submodule.mem_dualAnnihilator, ← away] at hh
    exact sub_eq_zero.mp (hh _ f.property)
  refine ⟨hall, equiv, ?_⟩
  intro laws s hs
  have red := reduction C q X (sourceTests M.d R).index P θ h laws s hs
  refine ⟨fun hX => (equiv hX).trans (forall_congr' red.1),
    fun hz => supp (red.2.1 hz), ?_⟩
  intro hx hz
  apply (((hSource M G).2.2 (sourceGeom M) (C.E.integral C.stable)).1 C.invariant.integral).mpr
  intro δ hδ
  have hd := supp (red.2.1 hz) δ hδ
  rw [hx, ClopenTests.supported_empty, Submodule.mem_bot] at hd
  exact sub_eq_zero.mp hd

theorem padicSupport : SupportStatement.{v,w} := ⟨orbitSupport, supportCriterion⟩

end Langlands.Stabilization.Local.PadicKey
