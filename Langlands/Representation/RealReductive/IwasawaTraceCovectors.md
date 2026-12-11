# Trace covectors in Iwasawa coordinates

`RealReductiveGroup.complexTraceCovector` extends pairing with a real Lie algebra
element under the positive trace form to a complex linear functional.
Conjugation by the maximal compact group preserves the pairing. Covectors from
the dagger-fixed subspace vanish on the compact Lie algebra, and those from the
split part of a parabolic also vanish on its nilradical.

For a minimal parabolic, `ParabolicPair.exists_iwasawaBasis_traceCovectors`
complexifies a real basis of the solvable Iwasawa subalgebra. A real covector
in these coordinates extends to the ambient real Lie algebra by projection
along the compact summand. In an orthonormal basis adapted to the Cartan
decomposition, the trace representative of this extension belongs to the
dagger-fixed subspace because all its compact coefficients vanish. This gives
the covectors used in Wallach, *Real Reductive Groups I* (1988), §3.5.9.
