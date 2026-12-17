# Changing the normalization by duality of pairs

`Langlands.Endoscopy.GLNormalization.normalization` proves
[`NormalizationStatement`](GLNormalization.md) for an arbitrary family $c$
satisfying `Correspondence.IsFullCorrespondence`. The comparison is derived
from AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Appendix F.1–F.4, pp. 202–207,
especially the five conditions and the normalization change on pp. 206–207.
The statement page gives the source identifiers and describes the restriction
to Weil–Deligne pairs.

## Duality and direction of the maps

Evaluation identifies $D$ with $D^{\vee\vee}$ on the level of pairs. On
monodromy, applying the two negative transposes to the evaluation functional
at $v$ gives $\ell\mapsto -(-\ell(Nv))$. The equality on pair classes lifts
through the injective forgetful map on the Frobenius-semisimple classes of a
fixed rank. Thus duality is bijective in every rank, as is the composite
$a(D)=c(D^\vee)$.

Geometric dual compatibility supplies an output parameter representing the
dual of $D$. Injectivity of the forgetful map identifies that output with
`parameterDual F D`, so $a(D)$ is a smooth dual of $c(D)$. Applying this
same fact at $D^\vee$ proves dual compatibility for $a$. Applying the
bijections and using double duality gives
$$
a^{-1}(\pi)=(c^{-1}(\pi))^\vee=c^{-1}(\tau)
$$
for every smooth dual $\tau$ of $\pi$. The last step uses the characterization
of the smooth dual by the contragredient class. These inverse maps give the
orientation of F.4.

## Reciprocity, rank one, twists and central character

Write $e$ for the geometric isomorphism from the Weil abelianization to
$F^\times$. Inverting its value gives $e_A(w)=e(w^{-1})$, suppressing the
projection to the abelianization. Its inverse sends $x$ to $e^{-1}(x^{-1})$.
Geometric order compatibility at geometric Frobenius therefore gives order
one at arithmetic Frobenius for $e_A$.

The pullback of a character by $e_A$ is the inverse of its pullback by $e$.
The dual of the scalar line identifies with this inverse character by
evaluation at one, with zero monodromy on both sides. Thus the dual of the
geometric rank-one witness maps under $a$ to the same automorphic character.
`rankOne_recGL` checks the inverse map for any realization of that character
using uniqueness of its automorphic class. It applies to either rank-one
compatibility assertion.

For a twist the identity on the underlying dual vector space intertwines
$(D\otimes\eta)^\vee$ with $D^\vee\otimes\eta^{-1}$, including monodromy.
Dualizing the geometric twist witness at $D^\vee$ now gives the Artin witness.
For the determinant, choose representatives of both parameter classes and
transport the determinant across their dual equivalence. The determinant of
the transpose equals the original determinant, so
$\det(D^\vee)(w^{-1})=\det D(w)$. Geometric central character compatibility
at $D^\vee,w^{-1}$ is exactly the required scalar action.

## Pair factors and a block with nonzero monodromy

`artin_factors` retains the geometric reciprocity family and epsilon system.
For every nontrivial $\psi$, the two geometric clauses at $D^\vee,E^\vee$
supply both automorphic witnesses for each self-dual measure. The
[tensor dual equivalence](../WeilDeligne/TensorDual.md) identifies the
geometric Euler factor there with that of $(D\otimes E)^\vee$. The epsilon
clause at the dual pairs is the definition from F.3 in these coordinates.
It retains the full monodromy term. `isArtinPairEpsilon_dual_iff` proves the
reverse comparison by double duality, still with the same $\psi$.

`specialTwo` realizes the uncentered local special block of rank two in the
parameter universe zero. It has open inertia kernel and diagonal Weil action,
semisimple since each coordinate is scalar. `specialTwo_comparison` checks
that monodromy is nonzero, identifies the dual as the twist by $\nu^{-1}$
using the [special block duality](../WeilDeligne/BlockDualProof.md), and
specializes smooth duality and both factor assertions against every second
parameter, of any positive rank in the same universe.

Finally `of_fullCorrespondenceStatement` takes the existence component of
[`FullCorrespondenceStatement`](../Correspondence/FullSpecification.md) and
applies the comparison. Existence itself and the equivalence with
$W_F\times\mathrm{SL}_2(\mathbb C)$ coordinates are outside this proof.
