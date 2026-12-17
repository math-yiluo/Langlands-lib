# A diagram-fixed spin lift for a change of simple pinning

`Langlands.Endoscopy.Real.realEllipticDescent` proves
[`RealEllipticDescentStatement`](RealEllipticDescentStatement.md) for every
$m>0$. Given complex units $c_\alpha$ indexed by positive roots in type
$D_{m+1}$, suppose that the diagram involution preserves the values on
roots of coroot height one. The proof constructs a diagram-fixed spin
torus point $t$ with $\alpha(t)=c_\alpha$ on those roots. It imposes no
condition on the other values.

This is an auxiliary calculation for the splitting invariant in the setting
of the pinned outer action on even special orthogonal groups in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
Appendix E.1, p. 195 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The coordinate argument below uses the Library's type D model.

## Constructing the point

Write $0,\ldots,m-1$ for the ordinary coordinates and $*$ for `none`,
the final coordinate. Let $e_i$ denote `EllipticSpin.axis i` with these
indices. For each ordinary $i$, let $d_i$ be the scale on $e_i-e_{i+1}$,
where the successor of $m-1$ is $*$. Set

$$
 a_*=1,\qquad a_i=\prod_{i\le k<m}d_k.
$$

`EllipticPosition.project_surjective` applied to
[`realEllipticSpin`](RealEllipticSpinProof.md) gives a spin point $t$
with vector coordinates $a$. The lift uses a square root of the product
of the coordinates in $\mathbb C^\times$. Since $a_*=1$,
`EllipticSpin.project_fixed` gives diagram fixedness for any such lift.

## Checking the simple values

`EllipticWord.height_coroot` computes the height of $e_i\pm e_j$ as
$\ell_i\pm\ell_j$, with $\ell_i=m-i$ for ordinary indices and $\ell_*=0$.
For ordinary $i<j$ the sum has height greater than one. A difference of
height one forces $j=i+1$. In this case `Finset.Ici i` is the disjoint
union of $\{i\}$ and `Finset.Ici j`. The homomorphism $t$ sends the
difference to $a_i/a_j$, and cancellation leaves $d_i$.

For $j=*$ either sign gives height one only at $i=m-1$. Then the product
for $a_i$ consists of $d_i$ alone. The two fork values $a_i/a_*$ and
$a_i a_*$ both equal $d_i$. The first is the prescribed difference value
by construction. For the second the proof applies the symmetry hypothesis
to $e_i+e_*$, which `swapLast` takes to $e_i-e_*$. This also covers
$m=1$, when there are no pairs of ordinary indices.
