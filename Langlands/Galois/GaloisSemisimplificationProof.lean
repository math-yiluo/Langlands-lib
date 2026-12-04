import Langlands.Galois.HarrisEvenGeometricMultiplicityStatement
import Langlands.Weil.Representation.Semisimplification

/-!
# Semisimplification of continuous Galois representations

Proof of `GaloisSemisimplificationStatement`: a continuous finite-dimensional representation of
the absolute Galois group of a field over a topological field has a continuous semisimple
representation of the same dimension, with the same characteristic polynomials, trivial wherever
the first one is. It is the case `G = Gal(K̄/K)` of the general
`FiniteRepresentation.exists_semisimplification`.
-/

noncomputable section

universe uK uL uV

namespace Langlands.GaloisRepresentation

/-- **Semisimplification of continuous Galois representations.** The direct sum of the
Jordan–Hölder factors, through `FiniteRepresentation.exists_semisimplification` for the absolute
Galois group. -/
theorem galoisSemisimplification : GaloisSemisimplificationStatement.{uK, uL, uV} := by
  intro K _ L _ _ _ A
  obtain ⟨B, hBc, hBs, hBr, hBchar, hBtriv⟩ :=
    FiniteRepresentation.exists_semisimplification A.val A.property
  exact ⟨⟨B, hBc⟩, hBs, hBr, hBchar, hBtriv⟩

end Langlands.GaloisRepresentation
