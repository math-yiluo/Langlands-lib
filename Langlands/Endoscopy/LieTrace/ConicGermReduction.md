# Finite restriction, descent and extension for Fourier germs

`ConicGermReductionStatement` is an internal reduction of
[`ConicGermDensityStatement`](ConicGermDensity.md) to three analytic statements.
It combines the fixed-level method of [shell descent](../Tempered/ShellDescentProof.md)
with induction on dimension and adjoint rank as in
[Cartan saturation](../LieKernel/CartanSaturationProof.md). The distributional
assertions below are separate hypotheses of the reduction. This module states
them and the implication.

Use a nonarchimedean local field $F$ of characteristic zero and a finite-dimensional
Lie algebra $Y$ over $F$ with central radical and the module topology. Write $N$
for `tripleCone Y`, consisting of zero and the raising elements of rational
triples. For $t\in F^\times$ with $t^n\to0$, write $q$ for the modulus of
multiplication by $t$ on additive Haar measure on $F$, i.e. the norm of
`Tempered.dilationRadius t`. Write $Bf(y)=f(t^{-2}y)$ and $d=\dim_F Y$.

`ConicGerm.InnerActions F P` requires $P(g,1)$ for the inner exponentials
$g=\exp(\operatorname{ad}x)$ for all sufficiently small $x$. It also requires,
for every rational triple $(h,z,w)$ and every $s\in F^\times$, a Lie
automorphism $g$ acting by $s^m$ on the $m$-eigenspace of $\operatorname{ad}h$
for all integral $m$, with $P(g,c)$ for some complex $c$ of modulus one.
The exponential condition uses Lie automorphisms and pointwise summation as in
`InnerGerm`. We call $D$ globally symmetric when $P(g,c)$ here means
$D(f\circ g)=cD(f)$ for all tests, expressed by `ScalesOn D Set.univ`.

## Finite restriction

`ConicHoweStatement` concerns any sequence $R_n$ of distributions on $Y$.
`LevelCovariance R G` requires $R_n(b)=cR_n(f)$ whenever $b=f\circ g$
for $(g,c)\in G$ and both tests are invariant by the compact open additive
subgroup $L$. This holds for all sufficiently large $n$ with threshold
depending on $L$ and uniform over $G$. `InnerLevels F R` requires such a
family containing the small inner exponentials with multiplier one and
requires the same property separately for each triple action with a unitary
multiplier. Assume also `Tempered.ConicVanishing` with scalar $t^2$ and cone
$N$. In particular the vanishing threshold on a compact set disjoint from
$N$ at a given level is uniform in the exponent used to bring a coset into
that set.

The conclusion `Tempered.LocalHoweBounds` says each test zero on $N$ is
killed eventually and at some compact open level the restrictions of all
sufficiently late $R_n$ belong to one finite-dimensional space. This is the
sequence analogue of [orbital Howe finiteness](OrbitalHoweProof.md). The
level condition allows comparisons of cosets at different levels by using a
common refinement.

## Descent in dimension

Give $Y$ the Borel measurable space and fix additive Haar measure $\mu$.
`DensityAt μ D x` means that on an open neighborhood of $x$, $D$ agrees on
all supported tests with integration against a function integrable on $Y$.
Fix a continuous nontrivial unitary additive character $\psi$ of $F$.
`Criterion ψ Y` specializes the local criterion to these spaces and character,
quantifying over the form, Haar measure and distribution.

`ConicDescentStatement` assumes the criterion with this character in every
strictly smaller dimension. Fix a nondegenerate, symmetric, Lie-invariant
bilinear form and let $A$ be `pairingFourierSB` for the form, character and
measure. Take a globally symmetric $D$ such that $D\circ A$ kills all tests
zero on $N$. If the centre is nonzero the conclusion is density at zero.
If the centre is zero it is density at every point outside $N$. These cases
correspond to descent to the derived algebra and descent to proper
centralizers, respectively, as in the dimension drops of Cartan saturation.

## Extension through the cone

`ConeExtensionStatement` concerns a centre-free $Y$ of positive dimension.
For a globally symmetric $D$ and a complex $c$ with $|c|\le q^d$, put
$E=D\circ B-cD$. The two conclusions are as follows.

* If $D$ has density at every point outside $N$ and $E$ has density at every
  point, then $D$ has density at every point.
* If $D$ kills every test zero on $N$ and $E=0$, then $D=0$.

The exponent is motivated by the [transverse weight sum](../LieKernel/CartanSaturationWeights.md).
At orbit rank $r$ the transverse dilation has determinant $t^{2d-r}$,
leaving a tangential volume factor $q^r$ in the square dilation. Since
$r<d$, the ratio $|c|/q^r$ is strictly less than one, the range for
summation over transverse annuli.

## The implication

The intended link is the sequence $R_n(f)=D(B^n A f)$. Finite restriction
controls the dilated germ, and eventual vanishing gives Fourier support on
$N$ for distributions annihilating the eventual kernel of $D\circ B^n$.
On this space an eigenvalue $a\ne0$ for precomposition by $B$ corresponds
after Fourier transformation to $q^{2d}/a$, by
`pairingFourierSB_scalarDilation`. Thus the uniqueness clause of extension
can bound eigenvalues on the original side. The inhomogeneous clause permits
induction on generalized eigenvectors once descent gives density outside
$N$. The reduction takes all three statements as hypotheses and retains
all the assumptions of the local criterion.
