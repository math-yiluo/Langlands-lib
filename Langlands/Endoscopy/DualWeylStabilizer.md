# Stabilizer of a point of the dual torus

Let $D$ be a finite reduced based root datum, with character and cocharacter
lattices $X,Y$, roots $\alpha_i$, coroots $\alpha_i^\vee$ and Weyl group $W$.
Write $Q=\sum_i\mathbb Z\alpha_i$. A point of the dual torus over a field $K$
is a homomorphism $\kappa:Y\to K^\times$. The Lean expression uses
`Multiplicative D.Y` for the source.

`DualWeylStabilizerStatement` says that if $X/Q$ is torsion free, then
for every such $K,\kappa$,

$$
\{s\in W\mid \kappa\circ s^*=\kappa\}
=\langle s_i\mid\kappa(\alpha_i^\vee)=1\rangle.
$$

The left side is expressed elementwise by `FixesDualPoint`, with $s^*$ the
contravariant `coweightEquiv` of $s$. The right side is `dualRootWeyl`.
The coroots of $D$ index the roots of the dual datum. Neither the rank of
$Q$ nor the rank of $X$ is required to be positive, and $Q$ need not span
$X$ rationally.

## Relation to the local Picard group

This lattice statement isolates the Weyl group calculation used in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.9, Proposition 3.9.2 and its proof, pp. 50–53. The saturation
assumption expresses torsion freeness of the character group of the centre.
It is suited to the auxiliary group $G_1$ whose centre is a torus, or
equivalently the situation in which the derived group on the dual side is
simply connected. One does not impose saturation on the original $G$ in
that argument. The statement concerns the reflection subgroup on root data.
Identifying it with the Weyl group of the connected dual centralizer and
passing to local Picard components are separate steps.

In the Weyl group containment in Proposition 3.9.2 on p. 50 the printed
$\pi_0(\mathcal P_v(J_a^0))$ should be read as the image of inertia
$\pi_a^\bullet(I_v)$, as in the proof on p. 53. The latter acts through
$W$ after a cameral point is chosen. The component group instead enters
through cocharacter coinvariants. For a subgroup of $W$ the corresponding
containment can be tested one element at a time by the displayed equality
when $X/Q$ is torsion free.
