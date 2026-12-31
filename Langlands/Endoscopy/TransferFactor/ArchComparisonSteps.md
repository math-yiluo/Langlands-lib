# Intermediate claims for archimedean choice independence

These internal propositions organize the proof of Langlands–Shelstad
(1987), Theorem 3.7.A, for `Arch.Weil.DeltaZeroIndependenceStatement`.
They specialize the comparison strategy of `WeilRelativeIndependence` to
`Arch.IsQuasiSplitChoice`, the sign pairing and the archimedean product.
The field is isomorphic to the real or complex field. In the statements
using [Weil transfer data](WeilRelativeStatements.md), the rational
splittings, Weil sections and torus correspondence stay fixed. The
auxiliary choices are those in [ArchFactors](ArchFactors.md).

`DeltaZeroIndependenceReductionStatement` separates transport of the tori,
change of splitting, and changes of $a$- and $\chi$-data. Transport uses
centralizers, correspondence of endoscopic roots, and transport of the
product of the two cohomological terms. Comparison of splittings needs
pinned realizations, Tits representatives and coherence of the two
$\chi$-data embeddings. Several propositions distinguish equality of
values from equality of cocycle classes. Each reduction is an implication
from its stated inputs. This module defines the claims.
