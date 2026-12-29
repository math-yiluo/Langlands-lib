# Proof of the transverse space construction

Write $E,B,H$ for the adjoint actions of $z,f,h$. The triple identities
give the three commutator relations of `IntegralSl2WeightsStatement`.

For a positive integral weight $m$, `Sl2Weights.positive_mem_range` uses a
nilpotence exponent $r$ of $E$. The polynomial
$P(X)=\prod_{0\le j<r}(X+j)$ maps the whole space into the image of $E$
when evaluated at $H$, by
`Langlands.Algebra.aeval_sl2NormalWeightPolynomial_mem_range`.
On the given weight space it acts by $P(m)\ne 0$ in characteristic zero,
so the weight space is contained in that image.

`Sl2Weights.normal_basis` uses the spanning theorem `integralSl2Weights`.
The images of the nonpositive integral weight vectors span the quotient by
$\operatorname{im} E$. Choose a basis from these images and lift each basis
vector to a weight vector. Linear extension defines a section of the
quotient. Its image $W$ is complementary to $\operatorname{im} E$, with
the lifted basis as required.

Expanding vectors in this basis proves stability of $W$ under $H$.
The positive weight inclusion for $m=2$ and directness show that no
nonzero weight-two vector lies in $W$. Applying `rankJump` now proves
the strict increase of adjoint rank along the affine slice.
