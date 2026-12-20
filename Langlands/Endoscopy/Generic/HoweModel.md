# Character germ models from finite-dimensional restriction

`HoweModelStatement` is a sufficient criterion for the local character
expansion used in AGIKMS, Appendix D.3, pp. 183–184. It combines
finite-dimensional restriction of Fourier germs with quotient orbital
measures and a calculation of Haar moduli.

Fix a finite dimensional space \(Y\) over a nonarchimedean local field
of characteristic zero, with a symmetric nondegenerate form, additive
character and additive Haar measure defining the Fourier operator \(T\).
A second countable locally compact Hausdorff nonarchimedean group \(G\)
acts continuously and commutes with scalars. Use a chart \(e\) taking
zero to the identity, a Haar measure on \(G\) and a family of admissible
representations. Fix a `CharacterGerm` specifying regular and lower
distributions with dimensions and a strict drop for the lower terms.
The input coefficient arrays are arbitrary.

Assume a continuous invariant map \(\chi\) to a finite power of the field
whose fiber over \(\chi(0)\) is the union of the listed regular and lower
orbits. Each regular orbit is open in this fiber, distinct from the other
regular orbits and disjoint from all lower ones. Each distribution is a
`QuotientOrbital` on its orbit, with `OrbitModulus` at its given dimension.

For a neighborhood of zero let \(L\) be its annihilator and fix nonzero
field elements \(t_n\to 0\). For each character require an invariant
distribution \(Q\) on \(Y\) supported on the saturation of a compact set
in the sense of `OrbitalSupport`. On all chart tests sufficiently near
zero the character must evaluate as \(Q(T\phi)\). Require that the
restrictions of the dilates of \(Q\) by \(t_n^2\) to \(L\)-invariant
tests lie in a finite dimensional subspace of the dual. Both \(Q\) and
this subspace may depend on the character.

Then there are coefficient arrays giving `CharacterGerm.AtOne` and
proofs of the square homogeneities. The resulting `GermModel` uses
the original action, distributions, chart and Fourier operator. It has
`OrbitFiber` for \(\chi\), `Orbital`, invariant regular orbital measures,
and `CharacterGerm.InvariantFiber` for the new coefficients. This
criterion leaves the Fourier representation, finite-dimensionality and
orbit calculations as inputs.
