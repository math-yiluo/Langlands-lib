# Stable transversals under a twisted Levi inclusion

`stableClassRestriction` proves
[`StableClassRestrictionStatement`](StableRestriction.md). This is the
assertion about representatives in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.3.1, p. 57, applied to the
upstairs spaces in the auxiliary extension. See also I.2.4, p. 34 for
the stable sum (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

Write $M$ and $G$ for the upstairs Levi and ambient group over the
nonarchimedean local field $F$ of characteristic zero. Let $i$ be the
group inclusion and $j(b)=i(b)z$ the twisted chart. Take $p$ strongly
regular in the Levi with $j(p)$ strongly regular in the ambient space.
Given a finite set $R$ of representatives for rational twisted conjugacy
in the stable class of $p$, we prove that $j(R)$ represents the rational
orbits in the stable class of $j(p)$ exactly once. The resulting
bijection sends each $r$ to $j(r)$ itself.

## Applying geometric descent

Let $K=\bar F$. The adjoint automorphism of the extended point is the
base change of the original twisted adjoint automorphism, since this
holds for inner automorphisms. `TwistedSemisimple.geometric` takes the
preserved Borel pair over $K$ and extends it to the algebraic closure
of $K$ used in the definition of twisted semisimplicity over $K$. This
second extension is a field isomorphism, so it preserves the Borel
subgroup and maximal torus. Applying base change to the factorization
and the two intertwining equations gives the required preserved pair.

In `RegularModel.geometric` the full fixed subgroup is represented by
the base change of the given smooth affine model. This group stays
commutative, and its identity component is a torus by
`IdentityComponent.baseChangeIso` and base change of tori. This proves
strong regularity over $K$ for both points.

The extension of $p$ is Galois fixed, so the identity conjugator
witnesses `InvariantClass` for every automorphism. Extending $j(p)$
gives the geometric inclusion of the extended $p$ by naturality of
scalar extension and preservation of multiplication by the origin $z$.
Thus `LeviCoordinates.corresponds_regular` applies
[`leviClassDescent`](LeviClassDescent.md) to obtain the three properties
of [`Corresponds`](LeviFibers.md) on the rational fibers of these two
geometric classes.

## Mapping the finite set

`LeviCoordinates.stable_transversal` uses these properties as follows.

* Each $r\in R$ belongs to the Levi fiber. The image property gives
  both strong regularity and stable conjugacy to $j(p)$ for $j(r)$.
* If $j(r)$ and $j(s)$ are rationally conjugate in $G$, reflection
  gives rational conjugacy of $r$ and $s$ in $M$. Uniqueness in $R$
  gives $r=s$. Taking the identity conjugator proves injectivity, so
  `Finset.map` forms the image using this embedding.
* For coverage, a rational point $q$ geometrically conjugate to $j(p)$
  must first be shown strongly regular. The ambient upstairs group is
  quasi-split and the twist is geometrically inner. Consequently
  [`StableRepresentatives.full_torus` and `regular_of_geometric`](StableCentralizer.md)
  give a torus as the full centralizer at $j(p)$ and a regular model
  at $q$. Now $q$ belongs to the ambient fiber. By coverage in
  `Corresponds` we can write $q=j(b)^g$ with $b$ in the Levi fiber
  and $g\in G(F)$. Write $b=r^m$ using $R$, with $m\in M(F)$. The
  two chart action identities give $j(r^m)=j(r)^{i(m)}$. Twisted
  conjugation acts on the right, so $q=j(r)^{i(m)g}$.

Finally `Finset.equivMap` identifies the indices in $R$ with the
members of the image. Its forward map gives the required equality of
points, allowing the stable sum to use exactly the same representatives.
