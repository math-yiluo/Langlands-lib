# Recognizing twists by local fixed lifts

Let $f:A\to B$ be an injective morphism of smooth integral representations of
the absolute Galois group of a number field. The quotient here is the abstract
additive group $B/f(A)$. For any homomorphism $d$ into the absolute Galois group,
`HasFixedLift` asks that a class have a representative in $B$ fixed along $d$.
`HasLocalLifts` imposes this separately at each finite and real place, with the
same embeddings as `absoluteSha`.

`mem_twists_iff_fixed_lifts` characterizes the subgroup `Parameter.twists` of
`ParameterLifts` as the globally fixed quotient classes with `HasLocalLifts`.
It gives a criterion independent of the choice of cocycle.

* For a representative $b$ of a globally fixed class, $g b-b$ belongs to the
  image of $f$. Composing this locally constant function with a set-theoretic
  inverse on the image gives a locally constant function $z$. Injectivity of $f$
  gives the crossed homomorphism identity, so `exists_push_boundary` yields a
  continuous cocycle with $f(z_g)=g b-b$.
* Along $d$, the identity $z_{d(g)}=d(g)a-a$ is equivalent to the invariance of
  $b-f(a)$. Every other representative has this form. This proves `hasFixedLift_iff`.
* `KerOneFiniteLevel.map_cohomologyπ_eq_zero_iff` identifies the coboundary
  equation with vanishing under restriction. Thus `hasLocalLifts_iff` tests
  exactly membership of $z$ in `localKernel A`. The result follows by applying
  `mem_twists` in both directions and `fixed_mod_ambient` in the forward direction.
