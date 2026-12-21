# Extracting the pinned Whittaker coefficient

`Langlands.Endoscopy.SplitBC.splitCoefficient` proves
[`SplitCoefficientStatement`](SplitCoefficientStatement.md) for split symplectic
and odd special orthogonal groups of rank $n$ over a nonarchimedean local
field $F$ of characteristic zero. The proof fixes the chart and the measures
before choosing the character family. It uses the same lattice to normalize
the distinguished orbit and to test the characters.

## The chart and the measures

Write $Y$ for the Lie algebra of $G$. The theorem
[`splitFiltration`](SplitFiltrationProof.md) gives the exponential chart $e$
at zero, symmetry and nondegeneracy of the trace form $\beta$, and an
opposite element $X=\sum_i c_i f_i$ with every $c_i\ne 0$. Here the $f_i$
are the negative simple root vectors, and $X$ is torus conjugate to
$\sum_i f_i$. By [`splitCentralizer`](SplitCentralizerProof.md), $X^j=0$
precisely when $j$ is at least the matrix size. The lemma
[`PrincipalPatch.dimension`](SplitOrbitPatchProof.md) gives
$\dim_F Y=n+2n^2$.

The filtration also gives a compact open lattice $L$ and scales
$t_k\in F^\times$ tending to zero. Its annihilator $B=L^\perp$ for
$\psi\circ\beta$ is compact and open by self-duality. With $d=[X,-]$ the
filtration gives $d^{-1}(sB)=sL+\ker d$ for every $s\in F^\times$.
These are the inputs to [`splitOrbitPatch`](SplitOrbitPatchProof.md).
For the given two-sided Haar measure $\mu$ and additive Haar measure $dY$,
it chooses $dg=a\mu$ with $a>0$, two-sided Haar measure $dh$ on
$H=\operatorname{Stab}_G(X)$, and a compatible measure $\nu$ on
$H\backslash G$. On sufficiently small compact open sets $W$ about the
chart origin, the volume identity is

$$
 dg(g e(W)g^{-1})=dY(W)\qquad(g\in G).
$$

## Homogeneity and isolation of the selected term

Suppose the distinguished distribution $D_{r_0}$ represents the orbital
integral at $X$ for $\nu$. The patch theorem gives an `OrbitPatch` on
$X+t_k B$ and square homogeneity for this distribution. For each other
regular term the hypothesis `OtherRegular` supplies its own representative
and quotient measure compatible with $dg$ and a two-sided stabilizer Haar
measure. Apply [`splitOrbitScaling`](SplitOrbitScalingProof.md) to these
data. Thus for every regular index $r$, test $\varphi$ and $s\in F^\times$,

$$
 D_r\bigl(y\mapsto\varphi(s^{-2}y)\bigr)=|s|_F^{2n^2} D_r(\varphi),
$$

where $|s|_F$ is the additive Haar modulus. This conclusion precedes the
character expansion hypothesis.

The same power computation as for $X$ shows that the other regular
representatives are nilpotent. Their orbits exclude $X$, so their
integrals satisfy `OtherNilpotent`, as do the lower terms by hypothesis.
Since $X$ has maximal nilpotence index,
[`splitOrbitOpen`](SplitOrbitOpenProof.md) excludes $X$ from all these
distribution supports.

## The character calculation

The finite-dimensional matrix algebra is second countable. Its unit group
embeds as an open subset and $G$ has the induced topology, so $G$ is second
countable. Local compactness now gives $\sigma$-compactness and hence
regularity of the locally finite Haar measure $dg$.

The conjugated volume identity and the patch at the scales $t_k$ give
`WhittakerLattices` by the last implication of `splitFiltration`.
For a germ with regular dimension $2n^2$, assume `D.AtOne` for $dg$, $e$
and the Fourier transform defined by $\psi,\beta,dY$. Assume also square
homogeneity of the lower terms in their respective dimensions and
Whittaker multiplicity at most one. With the regular homogeneity and
support conclusions above, [`ordinaryCoefficient`](OrdinaryCoefficientProof.md)
then identifies $D.\mathrm{coeff}(z,r_0)$ with $1$ if $\pi_z$ has a nonzero
functional for the pinned Whittaker character and $0$ otherwise.
