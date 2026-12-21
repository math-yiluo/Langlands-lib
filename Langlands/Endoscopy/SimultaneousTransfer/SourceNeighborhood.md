# Local constant terms by descent to the centralizer

This module gives a conditional passage from the [Lie algebra lifting
argument](LieInduction.md) to `Grading.SourceGerms`, following
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.4.2 (2)–(4), pp. 77–79.

For a chosen proper representative, `SourceIndex` includes each common
regular row on that Levi and each row on any other representative of the
same degree or any higher Levi. `point` embeds the row into the ambient
twisted space. `prescribed` reads the cuspidal class on the chosen Levi
and gives zero elsewhere.

`SourceDescent` permits the prescribed values to vanish locally, as at
a nonelliptic parameter in the argument on p. 78. Otherwise it requires
`SourceNeighborhood` data. These consist of a filtered Lie algebra
system with its regular extension and Fourier data, descent of the
cuspidal class to a Weyl and component invariant family, and lifting of
component invariant filtered classes to the ambient quotient. The row
hypotheses model the two descent comparisons in (4) and its application.
Every nearby row must either give zero on both sides, as for an increase
in split-center dimension, or be read on a local Levi with the same
factor on both sides. Its local index must approach the germ filter
uniformly over each parameter fiber. These are assumptions about the
chosen parameter and the geometry of descent. In particular a comparison
at a single point of a fiber does not suffice.

`SourceNeighborhood.lift` applies equivariant Lie algebra induction to
the descended cuspidal family. Equality of germs gives eventual equality
of evaluations in each local Levi. By convergence and finiteness they
hold over one parameter neighborhood at once. The two comparison
identities then give the prescribed values there. `germs_of_descent`
uses the zero class in the remaining case and shrinks to an open
neighborhood. `sourceGradingOfDescent` applies [clopen patching and
parabolic descent](LocalGrading.md) with the indicated row and geometry
hypotheses.
