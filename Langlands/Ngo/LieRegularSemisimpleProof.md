# Regular semisimple fibres of the characteristic map

`Langlands.Ngo.lieRegularSemisimpleProof` proves `LieRegularSemisimpleStatement`
for a split pinned group under `GoodCharacteristic`. The geometric assertions
come from Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), §1.4, pp. 12–13. The argument here uses the
characteristic polynomial of the adjoint differential to put every element
of a regular semisimple fibre in the Lie algebra of a maximal torus.

## Characteristic polynomials along a fibre

Take a matrix representation $\rho$ of $G$. Evaluate its differential at
the universal vector of $\mathfrak g$. The coefficients of the characteristic
polynomial are functions on $\mathfrak g$. By naturality of the tangent matrix
and of the characteristic polynomial, evaluating these functions at a vector
$Y$ gives the coefficients of the characteristic polynomial of $d\rho(Y)$.
Conjugation preserves this polynomial on every affine test algebra. The
coefficients therefore belong to `adjointInvariants G`. The isomorphism
in `IsCharacteristicMap` makes every such function take the same value at
two points with the same characteristic. This proves `RegularSemisimple.charpoly_eq`.

## A dimension bound and its consequence

Work over an algebraically closed field. Suppose $X$ is semisimple and
$\operatorname{ad}(Y)$ has the same characteristic polynomial as
$\operatorname{ad}(X)$. Write $Z$ for the semisimple part of $Y$. The
adjoint differential at $Z$ is the semisimple part of the adjoint
differential at $Y$, by `adjointDifferentialFamily_semisimpleKernel`.
On the kernel of $\operatorname{ad}(Z)$ the powers of $\operatorname{ad}(Y)$
act as the powers of its nilpotent part, since the two Jordan components
commute. Thus this kernel lies in the generalized zero eigenspace of
$\operatorname{ad}(Y)$. Its dimension is bounded by the multiplicity of zero
in the common polynomial. For $X$ that multiplicity is the dimension of the
ordinary kernel, by semisimplicity. Identifying the kernels with Lie
centralizers in finite coordinates gives `RegularSemisimple.finrank_le`,

$$
\dim\operatorname{Lie} C_G(Z) \leq \dim\operatorname{Lie} C_G(X).
$$

Now take $X$ in the Lie algebra of a maximal torus $T$, with Lie centralizer
exactly $\operatorname{Lie} T$. The toral vector is semisimple. Apply
`exists_isMaximalTorus_forall_tangent_of_pairwise` to the singleton $Z$ to
find a maximal torus $S$ whose Lie algebra contains $Z$. By commutativity,
$\operatorname{Lie} S$ lies in $\operatorname{Lie} C_G(Z)$. Conjugacy of
maximal tori gives $\dim\operatorname{Lie} S=\dim\operatorname{Lie} T$, so
the bound forces equality in this inclusion. The original element $Y$
centralizes $Z$ in the Lie algebra by `mem_elementCentralizerLie_semisimpleKernel`.
Consequently $Y$ lies in $\operatorname{Lie} S$. Conjugating $S$ to $T$
proves `RegularSemisimple.conjugate_of_charpoly`.

## From toral lifts to the whole fibre

Let $K/k$ be an algebraically closed extension and $c$ a $K$-point off the
discriminant. Use the splitting of $T$ to identify the character and
cocharacter lattices with finite free lattices. Then `toralRegularPoints`
gives a lift of $c$, and `toralTangent` identifies it with a tangent vector
$\xi$ of $T$. Restriction of the characteristic map to the torus puts its
image $X$ in the required fibre.

`RegularSemisimple.toral_rep` identifies the centralizer of $X$ in $G_K$
with the base change of the pinned torus. The torus fixes $X$ by
commutativity. For the reverse inclusion, test on an arbitrary $K$-algebra.
The adjoint equation transports back to $G$ and the toral coordinates extend
naturally, preserving invertibility of the root product. Apply `toralCentralizer`
and transport the resulting factorization back to $G_K$. Testing this on
the affine scheme representing the centralizer gives the inclusion on all
schemes. Taking tangent spaces now gives the required Lie centralizer.

For any $Y$ above $c$, apply `charpoly_eq` to the adjoint representation.
Compatibility of the tangent matrix with scalar extension gives the
polynomial equality in coordinates over $K$. Thus `conjugate_to_torus`
gives $g$ taking $Y$ to a toral vector. Its coordinates also lift $c$ by
adjoint invariance. Transitivity from `toralRegularPoints` relates the two
lifts by a Weyl element. `Chevalley.weyl_action` realizes this relation by
an actual conjugating point $a$. Then $g^{-1}a$ takes $X$ to $Y$, proving
`RegularSemisimple.orbit`.

Finally `RegularSemisimple.regularity` in `LieRegularSemisimpleDimension`
uses this orbit description and `toral_rep` to compare the stabilizer fibre
dimension with the rank at every point of the discriminant preimage. This
gives the inclusion in the regular open for every realization of the
adjoint action.
