# Realizing a lattice by an étale subgroup

`Langlands.Ngo.Counting.discreteLattice` proves `DiscreteLatticeStatement`
from [DiscreteLattice](DiscreteLattice.md). Let $G$ be a commutative group
scheme locally of finite type over a finite field $k$. Write $q=|k|$ and
let $\sigma$ be geometric Frobenius on $\bar k$, so that
$\sigma(a)^q=a$.

The proof constructs a `DiscreteSubgroup` with prescribed geometric image
$A\subseteq G(\bar k)$ and shows that inclusion of such images induces a
unique homomorphism over $G$. The construction uses only the torsion-free
and Frobenius-stability clauses of `IsComponentLattice`. It requires no
index bound on the image in the component group.

## Selecting the residue fields

For $p\in G(\bar k)$ write $x(p)$ for its underlying scheme point. The
map $\operatorname{Spec}\bar k\to\operatorname{Spec}k$ is integral and
$G$ is separated over $k$ by `Langlands.GroupScheme.fieldSeparated`.
Consequently $p$ is integral and its image is closed (`closed_point`).
The inclusion $\operatorname{Spec}\kappa(x(p))\to G$ is thus a closed
immersion. Its composite with the structure map of $G$ is locally of finite
type. By the field form of the Nullstellensatz this is a finite extension,
and it is separable since $k$ is perfect. In `field_data` these facts give
both finiteness of the residue field as a set and étaleness of its spectrum
over $k$.

Suppose $p$ and $p'$ have the same underlying point $x$. Factoring through
$\operatorname{Spec}\kappa(x)$ gives embeddings $a,b$ of the residue field
into $\bar k$ agreeing on $k$. The finite-field lemma
`FiniteField.exists_apply_eq_pow_card_pow_of_comp_eq` gives $n\geq 0$ with
$a(t)=b(t)^{q^n}$ for all $t$. Applying $\sigma^n$ gives $b=\sigma^n\circ a$.
Thus $p'=\sigma^n p$ by the coefficient action on points (`orbit`). This
order of the embeddings gives a **nonnegative** power of geometric Frobenius.

## Constructing the monomorphism

Let $S=\{x(p)\mid p\in A\}$. In `realize_set` the scheme and its map
are the coproduct and the map induced by the residue field inclusions

$$
D=\coprod_{x\in S}\operatorname{Spec}\kappa(x)
\xrightarrow{\ i\ } G.
$$

The structure map of $D$ is étale on each summand. The map $i$ is
surjective on stalks since the individual inclusions are closed immersions.
It is injective on the underlying spaces because the summands are indexed
by distinct points, each with a one-point spectrum. These two facts give a
scheme monomorphism by `SurjectiveOnStalks.mono_of_injective`.

A geometric point factors through $i$ exactly when its underlying point is
in $S$. For the reverse implication, use the residue field factorization
followed by the corresponding coproduct inclusion. By `orbit` and stability
of $A$ under $\sigma$, every geometric point above a point of $S$ belongs to
$A$. This proves the image equality in `realize_points`.

## Lifting operations and inclusions

The lemma `factor` handles a monomorphism $i:D\to X$ and a map $f:T\to X$
over $k$ with $D,T$ étale over $k$. Assume $f$ takes each geometric point
of $T$ into the geometric image of $i$. Consider the first projection
$a:T\times_X D\to T$.

* The map $i$ is locally of finite type because $D$ is locally of finite
  type over $k$. Hence $a$ is a locally finite type monomorphism and is
  formally unramified. Its composite to $\operatorname{Spec}k$ is formally
  unramified, flat over the field, and locally of finite presentation since
  the field is noetherian. The composite is therefore étale. As $T$ is
  étale over $k$, `Etale.of_comp` gives étaleness of $a$. A flat monomorphism
  locally of finite presentation is an open immersion.
* Every point of $T$ lies under a $\bar k$-point by
  `Scheme.exists_fac_of_etale_of_isSepClosed`. By assumption this geometric
  point lifts to the pullback, so $a$ is surjective.

The projection is therefore an isomorphism. Its inverse followed by the
second projection gives the desired factorization of $f$.

Apply `factor` to the identity section of $G$, the product on $D\times_k D$
after mapping both factors to $G$, and inversion after $i$. The subgroup
laws of $A$ give each geometric lifting condition. The construction
`Langlands.CategoryTheory.GroupObjectDescent.grpObjOfMono` equips $D$ with
these operations and the associated homomorphism lemma makes $i$ a group
homomorphism. On geometric points the map to its range $A$ is injective by
monicity. Torsion-freeness thus transfers to $D(\bar k)$.

Finally, if $L'(\bar k)$ has image contained in that of $L(\bar k)$,
apply `factor` to the two given subgroup inclusions. Composing with the
monomorphism $L\to G$ proves that the lift preserves unit and multiplication,
and cancellation proves uniqueness. This argument applies to arbitrary
`DiscreteSubgroup` objects.
