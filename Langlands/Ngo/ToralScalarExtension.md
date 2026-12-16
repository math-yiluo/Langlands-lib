# Scalar extension on the split toral quotient

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), uses the split toral quotient in §1.1, pp. 8–9, and the discriminant
and its relative form in §1.10, p. 20. This module isolates the coefficient
comparison for a fixed integral root datum. Write $X$ for the character
lattice and $A_R=\operatorname{Sym}_R(R\otimes_{\mathbb Z}X)$.

For a homomorphism $R\to S$ of commutative rings, `toralScalarMap R S X`
extends the assignment $x\mapsto 1\otimes x$ in $A_S$ by the tensor product
and symmetric algebra universal properties. The module proves its formulas
on scalars and on linear generators. It also proves that it commutes with
every Weyl transformation by checking both composites on those generators.
This gives `invariantScalarMap R S P` on the invariant subalgebras. With
finitely many roots this homomorphism sends the discriminant to the
discriminant by the product formula.

`ToralScalarExtensionStatement` asks for $S$-algebra isomorphisms

$$
 S\otimes_R A_R\simeq A_S,\qquad
 S\otimes_R A_R^W\simeq A_S^W
$$

sending $1\otimes f$ to the specified coefficient map in each case. These
formulas prescribe the maps on generators and make the two identifications
compatible with the inclusion of invariants. The joint statement assumes
$W$ finite and either $S$ flat over $R$ or $|W|$ a unit in $R$. The two
hypotheses reflect two ways of comparing invariants. They form the kernel
of the map $a\mapsto (wa-a)_{w\in W}$, which is useful for flat extensions.
When $|W|$ is invertible, averaging instead realizes them as the image of
an idempotent. In particular flatness applies to any extension from the
base field to a commutative algebra over that field.
