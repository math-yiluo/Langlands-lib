# Multiplicities in the classical torus epsilon factor

`Langlands.Endoscopy.Tempered.TorusSpectrumStatement` computes the
central Tate products in AGIKMS,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.5,
pp. 192–195, from the standard coordinate actions on complexified torus
characters. It then gives the Whittaker comparison used in D.3, p. 186,
and D.5, p. 189, for the product formulas of `Outer.WhittakerFactors.weight`.

`TorusAction C σ` describes an action of an abstract involution on a
complex vector space $W$ with a list $C$ of Cartan lines. In the split case
the action is the identity. In the even orthogonal case of rank $m+1$ it
negates the last coordinate and fixes the first $m$. In unitary size $n$ it
sends $(x_i)_i$ to $(-x_{n-1-i})_i$. These are the coordinate actions for
fixed split coordinates, inversion on the norm-one factor, and inverse
reversal on the unitary diagonal, respectively. The definition also allows
linear transport. Identification of a given torus with a coordinate model
is an input.

For a finite-dimensional $W$ the operator squares to the identity and
$$
\dim W^+ = C.\mathrm{trivial},\qquad
\dim W^- = C.\mathrm{quadratic}+C.\mathrm{middle}.
$$
Here $W^\pm$ are the eigenspaces for $\pm1$. Over a `PadicField` in `Type`,
fix an additive character $\psi$ and self-dual measure $\mu$. Write $e(b)$
for the central Tate factor of $x\mapsto(b,x)_F$ with these choices. Then
`spectralTate` is $e(1)^{\dim W^+}e(C.a)^{\dim W^-}$ and equals
`CartanLines.tateProduct`, denoted by $E(C)$. When $C.a$ is square the
quadratic character is trivial, even though the abstract involution may
have a negative eigenspace.

For three such models let the epsilon field in `WhittakerFactors` be the
quotient of the source spectral Tate product by the product of the other
two. At any supplied pair, `splittingWeight` evaluates the same factors
with the epsilon field set to one. It is nonzero and the Whittaker weight
is $E(C)/(E(C_1)E(C_2))$ times this splitting weight, in either product
convention. The statement concerns the product formula with the
discriminant term removed. It does not identify related pairs, prove
orbital transfer or compare two different splittings.
