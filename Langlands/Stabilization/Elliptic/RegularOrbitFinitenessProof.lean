import Langlands.Stabilization.Elliptic.RegularOrbitFinitenessReduction
import Langlands.Stabilization.Elliptic.RegularAdelicOrbitClosedProof
import Langlands.Stabilization.Elliptic.StrongClassCompactFinitenessProof
import Langlands.Stabilization.Elliptic.AdelicClassCompactFinitenessProof
import Langlands.Stabilization.Elliptic.LocallyFromAdelicLocusProof

/-! # Strongly regular elliptic orbits meeting adelic compact sets

This module proves `RegularOrbitFinitenessStatement` by applying the reduction
`regularOrbitFiniteness_of_inputs` to the four theorems `regularAdelicOrbitClosed`,
`strongClassCompactFiniteness`, `adelicClassCompactFiniteness` and
`locallyFromAdelicLocus`.
-/

namespace Langlands.Stabilization.Elliptic

/-- For a strongly regular elliptic stable class of an inner form, the geometric adelic and the
everywhere local conjugacy tests agree; finitely many stable classes and adelic classes above
them meet a compact set; the adelic conjugation orbit maps are proper; and the orbital
integrands of compactly supported continuous functions are integrable. -/
theorem regularOrbitFiniteness : RegularOrbitFinitenessStatement :=
  regularOrbitFiniteness_of_inputs regularAdelicOrbitClosed strongClassCompactFiniteness
    adelicClassCompactFiniteness locallyFromAdelicLocus

end Langlands.Stabilization.Elliptic
