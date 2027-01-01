# Proof of separation and Hermitian estimates at finite level

`levelTests` constructs both tests from a single intertwiner to an irreducible
admissible unitarizable inducing representation. If the given pair of block
vectors is nonzero, the separation result of `ReturnKernels` gives an
intertwiner whose pointwise application to at least one of their sections is
nonzero. Choose a common compact open for the Iwasawa decompositions, pack
the fixed spaces into the compact pictures and apply the intertwiner there.
Composing with the compact norm models gives the maps $f,g$. Vanishing in a
norm model implies vanishing on the chart compact subgroup, which would force
vanishing of the corresponding projected section everywhere.

For each direction the common initial region construction of `ReturnContinuation`
provides continued families for both inducing representations. The chosen
parameter map takes imaginary twists to unitary characters, as each evaluation
is a lattice phase. Thus `projected_estimates` applies at common regular points
of the two compact families for the original representation.

On an open dense set of imaginary twists `compare_scaled` identifies the packed
block operators with the compact operators up to fixed nonzero Haar factors
$c,d$ in the forward and reverse directions. If the compact adjunction and
inverse bound have constants $k,C$, the block constants are
$\overline d k/c$ and $C/|c|$. This follows by conjugate linearity in the first
entry and homogeneity of the norm, as formalized in `rescale_tests`.

At every point of the prescribed regular set the two block fractions are
continuous and coincide there with the given families. The pointwise limit
argument `tests_at` now extends both estimates from the open dense set. The
prescribed set itself can be arbitrary within the common regular locus.
