# Evaluating the inverse diagram map on characters

`diagramToralPoint` sends $r\otimes y$ to the linear form on integral
characters given by $\chi\mapsto r\langle\chi,y\rangle$.
`diagramCenterPoint` performs the same evaluation on the full integral
dual of the connected centre's cocharacter lattice.

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3,
p. 151, takes the inverse of the map from the barred side to the first
torus. For a splitting $(s,z)$ of this inverse, write $(u,v)=z(y)$.
Then `diagramBarredCoordinates` combines $s(x)$ with $u$ in the barred
endoscopic torus. Before evaluation, write $a$ for that combination.
The integral map from this torus and the ambient centre is
\[
 (a,b)\longmapsto \pi\bigl(f(h(a))+g(b)\bigr).
\]
Here the formula on lattices extends by linearity to the Lie coordinates.
`IsDiagramTranspose` specifies its transpose $\varphi$ on characters
by the integral pairings. The first part of `DiagramCartanStatement`
asserts uniqueness and existence of this transpose and the equality of
the first Lie point at $(x,y)$ with the evaluation of $(a,v)$ after
$\varphi$. This is the character form of the full diagram identity,
including the ambient central coordinate.

The second part identifies $s$ after evaluation with `toralTransport`
for any `IsDiagramIsogeny`. It includes invertibility of the character
indices and of two over the characteristic-zero field. The value on
the second root matched to $i$ is the value on the first root divided by
`P.multiplier i`. The statement also gives preservation and reflection
of regularity and of equality of full Weyl orbits on the semisimple
summands. These are the geometric parts of the correspondence in §3.7,
p. 140, and Waldspurger, *Endoscopie tordue*, manuscript §1.7, pp. 13–14.
They arise from conjugating the root reflections by the rational
isogeny. The statement concerns toral coordinates over a field, with
no assertion here about rational representatives or the additional
regularity test in the ambient barred group.
