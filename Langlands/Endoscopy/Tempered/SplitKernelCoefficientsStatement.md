# Kernel coefficients and Whittaker characters in types B and C

`SplitKernelCoefficientsStatement` gives a derived version of the
regular coefficient calculation used in AGIKMS, Appendix D.4,
pp. 188–189, for the split symplectic and odd special orthogonal matrix
models. It records how a change of trace pairing affects the character
in standard unipotent coordinates.

Let \(F\) be a nonarchimedean local field of characteristic zero with
a complete ultrametric norm, and \(K\) an algebraic closure of \(F\).
For either family and any rank \(n\), take the isometry scheme of
`SplitBC.gram` with the determinant-one condition for the odd orthogonal
family. Use the defining representation, the matrix group `points`
and its Lie subspace `lieSpace`. The regular nilpotent predicate is
\(y^j=0\) exactly when \(j\) is at least the matrix size, and the
regular orbit dimension used in the formula is \(2n^2\).

`ClassicalKernelCoefficients` gives affineness and local finite type,
a topological group isomorphism \(b\) and a continuous linear equivalence
\(L\) realizing the defining representation and its differential and
intertwining the adjoint actions. There exists an exponential chart at
zero with `ConjugacyChart` and value one at zero. Every \(c\in F^\times\)
gives a symmetric nonsingular invariant pairing
\(B(v,w)=c\,\mathrm{tr}(L(v)L(w))\).

For every rational exponential chart at zero and nontrivial unitary
additive character \(\psi\), `KernelGermCoefficients` holds with this
pairing and the following relation `WhittakerAt`. A similitude \(P\)
sends the given nilpotent by conjugation to a torus conjugate of the
sum of negative simple vectors. Conjugation by \(P\) induces a topological
automorphism of the matrix group. The subgroup and character are the
inverse image of the standard unipotent subgroup and the pullback of
its standard Whittaker character formed with \(s\mapsto\psi(cs)\).

In particular, under the connected reductive, topology, measure, expansion,
homogeneity and orbit fiber hypotheses of `KernelGermCoefficients`, one
obtains a compact normalized kernel and the rescaled character germ with
stable row slices. For each regular orbit one can use a character as above,
pulled back further by \(b\). Under the multiplicity bound for this
character, the regular coefficient equals the indicator of a nonzero
Whittaker space. The kernel uses the original \(\psi\).
