# Comparing Killing forms by trace-zero summands

`KottwitzKillingDecompositionStatement` is an internal geometric criterion
for the local sign computation. Let $K$ be a nonarchimedean local field of
characteristic zero, $G$ an affine connected reductive $K$-group which is
not quasi-split and $Q$ the affine model in any `QuasiSplitInnerForm G`.
The assertion compares the functions $x\mapsto \kappa(x,x)$ on the full
Lie algebras of $Q$ and $G$, in that order. It asks for a comparison
`KottwitzHilbert.TraceDecomposition k` for which
$r(Q)-r(G)=k+2z$ for some integer $z$, using the natural-number values
of the split ranks.

## The comparison

The comparison is the one in
[`KottwitzTraceReductionStatement`](KottwitzTraceReductionStatement.md).
Isometric functions contribute zero. A trace-zero pair for a division
algebra of reduced degree $d$ contributes $d-1$. Its split member uses
the ordinary trace of the square on trace-zero endomorphisms, and its
division member uses the reduced trace of the square on elements of
reduced trace zero. Orthogonal sums add the indices. Linear changes of
coordinates and transfers along finite extensions by surjective linear
functionals preserve the index.

The motivation is the anisotropic derived group of a minimal Levi, as in
`titsAnisotropicKernel` for semisimple groups with Tits index data.
`simplyConnectedAlmostSimpleWeilRestriction` and
`localAnisotropicSimplyConnectedClassification` suggest comparing factors
of its simply connected cover with split special linear groups over finite
extensions. A degree $d$ factor would contribute $d-1$ to the rank
difference, which is odd precisely for even $d$. A transfer functional allows
both a scale on the invariant form and transfer to $K$. Identifying these
summands with the restrictions of the ambient Killing forms, matching the
other summands and verifying the rank count are all part of the criterion.

## Filling the radical

`KottwitzKillingDecompositionReductionStatement` asserts that this
criterion implies `KottwitzTraceCondition`. The conclusion asks for a
comparison on diagonals of equal length with nonzero coefficients negated
and zero coefficients replaced by ones. The geometric criterion instead
compares the original forms directly, with no choice of bases. The
motivation for this implication is that trace-zero pairs are nonsingular
in characteristic zero, also after transfer by a surjective functional.
Thus common singular summands should account for both radicals. This
module states both propositions and contains no proof of either.
