# Extending an inclusion of maximal tori

`Langlands.Group.MatrixTorusExtension.extension` proves `ExtensionStatement`.
The proof derives the matrix result from existence and rigidity of isogenies
of reductive group schemes. The key is to supply the missing central torus
before applying the isogeny theorems.

## Constructing the homomorphism

`IsChart.model` realizes the two matrix groups as complex points of reductive
groups $A$ and $B$ with maximal tori. It identifies the curve roots with
scheme roots. In these coordinates the prescribed pullback $f$ on characters
is surjective, bijective on roots and compatible with Weyl actions.

`Model.cover` uses a split torus $C$ with character lattice $\ker f$.
Summing a projection onto this kernel over the target Weyl group gives an
invariant map $r$ killing all roots and acting by a nonzero integer on the
kernel. Thus $(f,r)$ is injective of full rank and takes the roots of $B$
bijectively to the roots of $A \times C$. The reflection argument in
`MatrixTorusExtension.Isogeny` supplies the coroot compatibility needed to
realize this pullback by a central isogeny $A \times C \to B$.

Restrict this isogeny to $A$ to obtain `Cover.emb`. Its kernel lies in the
maximal torus and is trivial by surjectivity of $f$. The resulting closed
immersion induces the prescribed map on torus points. Surjectivity of the
isogeny on complex points shows that each target point is a central point
times a point in the image.

## Returning to matrices

`Model.equiv` identifies the complex points with the given matrix subgroup.
The closed embedding theorem for rational matrices makes this identification
a homeomorphism, so its inverse is a closed embedding (`Model.symm_closed`).
`Cover.matrix` composes that inverse with the representation of $B$ restricted
along `Cover.emb`. The restricted representation is closed, so the composite
is a closed embedding for the usual topologies. Its image lies in the given
target subgroup. Evaluating the torus formula and the central factorization
in the two representations proves `matrix_torus` and `matrix_generate`.

## Compatible conjugations

In `matrix_conjugate`, realize conjugation by $g^{-1}$ and $g_1$ as scheme
automorphisms of $A$ and $B$. Compose the first automorphism, `emb` and the
second automorphism in that order. For a source torus point $j(z)$, write
$g^{-1}j(z)g=j(w)$ using normalization. Compatibility at $w$ and injectivity
of $j$ imply that conjugation by $g_1$ sends the prescribed image of $w$ to
that of $z$. Thus the composite agrees with `emb` on torus points. This
argument needs no separate use of normalization of the target torus.

`Cover.unique` extends both maps over the same central factor and applies
isogeny rigidity. The central factorization moves the conjugator into the
image of $A$. Evaluating the resulting equality at $h'=ghg^{-1}$ and
transporting the conjugator to a matrix $t$ in the source gives
$g_1 i(h) g_1^{-1} = i(t h' t^{-1})$ with one $t$ for all $h$.
