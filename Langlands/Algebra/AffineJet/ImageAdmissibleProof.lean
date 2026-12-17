import Langlands.Algebra.AffineJet.PolynomialLiftingProof
import Langlands.Algebra.AffineJet.Truncation

/-! # Images of admissible sets of arcs under polynomial maps -/

namespace Langlands.AffineJet

open PowerSeries

universe u v

/-- **GKM, Proposition 10.4.1.** A uniform bound on the Jacobian order gives a
level of admissibility for the image of an admissible set of arcs. -/
theorem imageAdmissible : ImageAdmissibleStatement.{u, v} := by
  intro k J _ _ _ f Z M e N hZ hord hN hMN
  apply Set.Subset.antisymm (Set.subset_preimage_image _ _)
  rintro y ⟨_, ⟨z, hz, rfl⟩, hy⟩
  obtain ⟨d, hd, hde⟩ := ENat.le_natCast_iff.mp (hord z hz)
  have hlift := (polynomialLifting k J f z d (N - e) hd (by omega)).2
  have hcongr : ∀ j, X ^ (N - e + d) ∣ y j - evalArc f z j := by
    intro j
    exact (pow_dvd_pow _ (by omega)).trans ((truncate_eq_iff N _ _).mp hy.symm j)
  obtain ⟨x, hx, rfl⟩ := hlift (show y ∈ _ from hcongr)
  refine ⟨x, ?_, rfl⟩
  rw [hZ.mono (show M ≤ N - e by omega)]
  exact ⟨z, hz, ((truncate_eq_iff (N - e) x z).mpr hx).symm⟩

end Langlands.AffineJet
