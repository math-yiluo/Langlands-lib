# Orbital measures from a single torus measure

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §2.1
p. 122 and §3.3 p. 137, fixes Haar measures on the endoscopic Levi
tori and reuses them for the induced data. Sections 2.4 and 2.8,
pp. 124 and 127, use the normalized ambient measure and the measure
transported to the connected centralizer to form an orbital integral.

`RegularTorusHaar` records a torus \(S\) with its initial Haar measure.
Its positive subgroup is compact open, so its mass \(b\) is finite
and strictly positive. It can be defined before selecting any
rational representative.

`FrameCentralizers` supplies a matching frame for a diagram origin,
a topological group identification of \(S(F)\) with the quotient
torus points, and closed embeddings of the fixed torus in the Levi.
Their images in the chosen ambient chart must be the specified
connected centralizers. The construction assumes these realizations.

The measure `du` is the image of the initial measure on the quotient
torus. `dw` is its unique local transfer to the fixed torus by
[DiagramFrameHaar](DiagramFrameHaar.md). That transfer preserves
the positive mass. Each closed embedding, followed by the Levi
inclusion and the chart, is a closed embedding on rational points.
Restriction to its image therefore gives a topological group
isomorphism `points`.

`orbit` pushes `dw` through this isomorphism. Right invariance follows
from reductive unimodularity on the ambient group and on the torus.
The quotient integration theorem then provides the compatible measure
on the left quotient. The isomorphisms preserve convergence of the
successive residue characteristic powers, proving `orbit_mass`.

Given the metric, the character and the defining integral formula
with these measures, `ambient` constructs
[`PositiveAmbient`](PositiveAmbient.md). Its positive mass is \(b\)
for every frame built from the same initial choice. The maximal compact
volume can still depend on the fixed torus. Identifying the local
group transfer with the Lie prescription in §2.8 is a separate step.
