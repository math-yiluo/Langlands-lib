import Langlands.Algebra.AffineJet.FirstOrderProof
import Langlands.Algebra.AffineJet.JetKernelProof
import Langlands.Algebra.AffineJet.PolynomialLiftingProof
import Langlands.Algebra.AffineJet.PolynomialTruncationProof
import Langlands.Algebra.AffineJet.Truncation

/-! # Fibres of polynomial maps on jets -/

namespace Langlands.AffineJet

open PowerSeries

universe u v

/-- **GKM, Lemma 10.5.1**, restricted to an admissible set of constant Jacobian order. -/
theorem jetFibre : JetFibreStatement.{u, v} := by
  intro k J _ _ _ f Z e N y hN hZ hord
  have he : e ≤ N := by omega
  have hEval := (polynomialTruncation.{u, v, v, u} k J J N f).1
  -- All jets in the affine component agree with its base point below degree N - e.
  have hproj (x) (hx : x ∈ Z) (w) (hw : w ∈ fibreComponent N f x) :
      project (Nat.sub_le N e) w = truncate (N - e) x := by
    rw [fibreComponent, AffineSubspace.mem_mk', vsub_eq_sub] at hw
    funext ⟨j, r⟩
    exact sub_eq_zero.mp ((jetKernel k J (jacobianAt f x) e N (hord x hx) he).2
      _ hw j (Fin.castLE (Nat.sub_le N e) r) r.isLt)
  -- On this congruence class, the linear term detects equality of the output jets.
  have hlocal (x z : J → PowerSeries k) (hz : truncate (N - e) z = truncate (N - e) x) :
      truncate N z ∈ fibreComponent N f x ↔ truncate N (evalArc f z) = truncate N (evalArc f x) := by
    rw [fibreComponent, AffineSubspace.mem_mk', vsub_eq_sub, ← JetKernel.truncate_sub,
      JetKernel.mem_ker_jetLinearMap_iff, truncate_eq_iff]
    apply forall_congr'
    intro i
    have h := firstOrder k J J f x (z - x) (N - e) ((truncate_eq_iff _ _ _).mp hz) i
    rw [add_sub_cancel] at h
    exact (dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow _ (by omega)).trans h)).symm
  refine ⟨?_, ?_, ?_⟩
  · ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, SetLike.mem_coe, exists_prop]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hw⟩
      rw [hEval] at hw
      have hdiv : ∀ j, (X : PowerSeries k) ^ (N - e + e) ∣ y j - evalArc f z j := by
        rw [Nat.sub_add_cancel he]
        exact (truncate_eq_iff _ _ _).mp hw.symm
      obtain ⟨x, hx, hfx⟩ := (polynomialLifting k J f z e (N - e) (hord z hz) (by omega)).2 hdiv
      have hxz := (truncate_eq_iff (N - e) x z).mpr hx
      refine ⟨x, ⟨JetKernel.mem_of_admissible hZ hz hxz, hfx⟩, (hlocal x z hxz.symm).mpr ?_⟩
      rwa [hfx]
    · rintro ⟨x, ⟨hx, hfx⟩, hw⟩
      have hlow := hproj x hx w hw
      have hlift : truncate (N - e) (lift w) = truncate (N - e) x := by
        rw [← project_truncate (Nat.sub_le N e), truncate_lift, hlow]
      refine ⟨⟨lift w, JetKernel.mem_of_admissible hZ hx hlift, truncate_lift w⟩, ?_⟩
      rw [← truncate_lift w, hEval, ← hfx, ← hlocal x (lift w) hlift, truncate_lift]
      exact hw
  · intro x hx
    rw [fibreComponent, AffineSubspace.direction_mk']
    exact (jetKernel k J (jacobianAt f x) e N (hord x hx) he).1
  · intro hinj x hx z hz hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw hw'
    exact hne (hinj hx hz ((hproj x hx.1 w hw).symm.trans (hproj z hz.1 w hw')))

end Langlands.AffineJet
