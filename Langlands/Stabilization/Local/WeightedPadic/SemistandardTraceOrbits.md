# A common maximal split torus for inducing representatives

`SemistandardTraceOrbitsStatement` strengthens the existence assertion in
`TraceOrbitsStatement`. For a rational twisted source $M$ over a
nonarchimedean local field of characteristic zero, fix full lattice coordinates
$e$ for its twisted height and assume `AdmissibleCharacter M`. The assertion
asks for a collection `O : TraceOrbits e` and one maximal split torus of the
underlying group of $M$ contained in every embedded inducing Levi of `O`.
The collection retains its spanning, level finiteness and common level
realization properties. The two assertions about the action of twists in
`TraceOrbitsStatement` are separate from this existence question.

`SourceApartment M` records a commutative group scheme $T$ and an embedding
$i$ exhibiting it as a maximal split torus. For a Levi chart $Q$,
`SourceApartment.InLevi` asks for a factorization of $i$ through the composite
of the Levi and parabolic inclusions, as group scheme maps over the ground
field. No compact subgroup is specified by this factorization.

The motivation for this internal formulation is Waldspurger, *La formule des
traces locale tordue*, arXiv:1205.1100v2, §§6.1–6.2, pp. 128–129. In §6.2
the inducing Levis contain a fixed minimal Levi, so one can retain a common
maximal split torus. Keeping this choice in the virtual trace formulation
allows the construction of rational chambers to use a single apartment
across the inducing collection. This is a proposed input to descent, with
the precise orbit requirements given by `TraceOrbits`.
