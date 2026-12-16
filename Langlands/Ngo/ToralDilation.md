# Dilation on the toral space and its quotient

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §1.1, p. 9, describes homotheties on the Lie algebra of the torus
and their compatibility with the quotient map. Section 1.10, p. 20, gives
the product defining the discriminant. The formulation here works over a
commutative ring $R$ with a fixed root datum and finite root set $I$.

## Affine points

Let $A$ be an $R$-algebra. `dilateToralPoint a x` sends the linear generator
of a character $\lambda$ to $a\,x(\lambda)$, for $a\in A$ and an $A$-point
$x$ of the toral space. It uses the universal property of the symmetric
algebra. The formula on linear generators implies compatibility with the
Weyl action by extensionality. Applying the product formula for the
discriminant then gives

$$
 D(\pi(a x))=a^{|I|}D(\pi(x)).
$$

The exponent counts both members of each opposite pair. These point
calculations in the module permit any scalar, including zero.

## Scheme actions

`ToralDilation R P` consists of two left actions of $\mathbb G_m$ over
$\operatorname{Spec} R$, with the following properties.

* On toral points the action is `dilateToralPoint` for a unit in the test
  algebra, identified with a point of the multiplicative group.
* The quotient morphism intertwines the actions on all test schemes.
* On every affine test, $D(a c)=a^{|I|}D(c)$ for each point $c$ of the
  quotient. `toralBasePoints` translates between algebra coordinates and
  morphisms of schemes by full faithfulness of relative Spec.

The last condition applies even when $c$ has no specified toral lift.
`ToralDilationStatement` asks for existence and uniqueness of this pair of
actions. The extension to general rings is motivated by the grading on the
symmetric algebra. Each Weyl transformation preserves degree, so the
invariant subalgebra inherits the grading, and the discriminant is
homogeneous of degree $|I|$.
