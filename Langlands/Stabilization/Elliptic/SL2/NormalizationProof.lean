import Langlands.Stabilization.Elliptic.SL2.NormalizationSums
import Langlands.Stabilization.Elliptic.SL2.StrongIndexProof
import Langlands.Stabilization.Elliptic.RegularOrbitFinitenessProof

/-! # Comparison of general and trace-indexed orbital integrals for SL₂

This module proves `NormalizationStatement` by applying `normalization_of` to the
strong-index theorem `strongIndex` and the finiteness theorem `regularOrbitFiniteness`.
-/

namespace Langlands.Stabilization.Elliptic.SL2

/-- For SL₂ over a number field, every identity twisting of a trace index preserves the
geometric fibre of each trace, the relative Tamagawa invariant of every strong representative
centralizer is two, and for transported torus measures the general regular elliptic term, the
stable orbital integrals and every normalized adelic orbital integral agree with their
trace-indexed formulas. -/
theorem normalization : NormalizationStatement :=
  normalization_of strongIndex regularOrbitFiniteness

end Langlands.Stabilization.Elliptic.SL2
