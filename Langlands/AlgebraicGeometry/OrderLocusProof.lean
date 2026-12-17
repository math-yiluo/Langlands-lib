import Langlands.AlgebraicGeometry.JetSpecialization
import Langlands.Algebra.AffineJet.PolynomialTruncationProof

/-! # Jets of fixed polynomial order -/

namespace Langlands.AffineJet

/-- The exact order locus is locally closed and detects order over every field extension. -/
theorem orderLocus_spec : OrderLocusStatement := by
  intro k J _ N D d
  let f := fun _ : Unit => MvPolynomial.map PowerSeries.C D
  let c := fun j : Fin N => jetPolynomials N f ((), j)
  constructor
  · refine ⟨_, _, (PrimeSpectrum.basicOpen (c d)).isOpen,
      PrimeSpectrum.isClosed_zeroLocus (c '' Set.Iio d), ?_⟩
    apply Set.ext
    intro p
    constructor
    · rintro ⟨h, hd⟩
      refine ⟨hd, ?_⟩
      rintro _ ⟨j, hj, rfl⟩
      exact h j hj
    · rintro ⟨hd, h⟩
      exact ⟨fun j hj => h ⟨j, hj, rfl⟩, hd⟩
  · intro K _ φ a
    have hC : (PowerSeries.map φ).comp PowerSeries.C = PowerSeries.C.comp φ :=
      RingHom.ext (PowerSeries.map_C φ)
    have hc (j : Fin N) : MvPolynomial.eval₂ φ (truncate N a) (c j) =
        PowerSeries.coeff j.val (MvPolynomial.eval₂ (PowerSeries.C.comp φ) a D) := by
      refine ((polynomialTruncation k J Unit N f).2 K φ a ((), j)).trans ?_
      simp only [truncate, evalArc, f, MvPolynomial.eval_map, MvPolynomial.eval₂_map, hC]
    change (∀ j : Fin N, j < d → MvPolynomial.eval₂ φ (truncate N a) (c j) = 0) ∧
      MvPolynomial.eval₂ φ (truncate N a) (c d) ≠ 0 ↔ _
    simp only [hc, PowerSeries.order_eq_nat]
    constructor
    · rintro ⟨h, hd⟩
      exact ⟨hd, fun i hi => h ⟨i, hi.trans d.isLt⟩ hi⟩
    · rintro ⟨hd, h⟩
      exact ⟨fun j hj => h j.val hj, hd⟩

end Langlands.AffineJet
