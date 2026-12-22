# Proof: the Kottwitz group of the quadratic norm-one torus

The module `Langlands.Stabilization.Elliptic.SL2.DualProof` proves
[`Langlands.Stabilization.Elliptic.SL2.DualStatement`](Dual.md) as the theorem
`Langlands.Stabilization.Elliptic.SL2.normOne_kottwitzGroup`. The data are an
`AlgebraicFundamentalGroup.Choice` `a` over a number field $F$ whose torus $T$
is isomorphic, by `e`, to the norm-one torus $T_E$ of $E=F[\eta]/(\eta^2-d)$
with $d$ nonsquare, and whose morphism $T_1\to T$ from the preimage torus is
an isomorphism. All lattices are taken over $\Omega=\overline F$, the
`AlgebraicClosure F`.

The proof has two parts. The first uses only that $T_1\to T$ is an
isomorphism. The second uses the quadratic norm-one torus.

## An isomorphic preimage torus

Assume only `IsIso a.scToTorus`.

* `isoCorootEquiv` is the additive equivalence $X_*(T_1)\simeq X_*(T)$
  obtained by applying `cocharacterLattice.congr` to the base change of the
  isomorphism $T_1\simeq T$. By `isoCorootEquiv_apply` it is the cocharacter
  map `a.corootMap` by definition, so the cocharacter map is surjective
  (`corootMap_surjective_of_isIso`).
* The character module of the dual centre is the quotient of $X_*(T)$ by the
  range of the cocharacter map, which is all of $X_*(T)$. So the quotient is
  trivial, and so is the group of its fixed characters
  (`subsingleton_fixedDual_centre_of_isIso`).
* Pulling back along a surjective map is injective, so the restriction map
  `fixedToSc` from fixed characters of $X_*(T)$ to fixed characters of
  $X_*(T_1)$ is injective (`fixedToSc_injective_of_isIso`).
* In the other direction, `fixedOfSc` composes a fixed character of
  $X_*(T_1)$ with the inverse of `isoCorootEquiv`. It is again
  Galois-fixed because the cocharacter map is Galois-equivariant
  (`a.corootMap_galois`). `fixedToSc_fixedOfSc` shows that `fixedToSc`
  undoes it.
* Over a number field, every fixed character of $X_*(T_1)$ is therefore the
  restriction of a global fixed character, and `torusToKottwitz` sends such
  restrictions into the Kottwitz group. So `kottwitzGroup a = ⊤` (`kottwitzGroup_eq_top_of_isIso`),
  and `torusToKottwitz` is bijective (`torusToKottwitz_bijective_of_isIso`).

## The quadratic norm-one torus

Now assume that $T$ is isomorphic to $T_E$.

* $E$ has degree two over $F$ (`finrank_extension`). Since $E/F$ is
  separable, it has exactly two $F$-embeddings into $\Omega$
  (`card_extension_embeddings`, using `WeilGm.separableEmbedding_card`).
* For an embedding $i$, the library module
  [`QuadraticKappa`](../../../Endoscopy/LocalDuality/QuadraticKappa.md)
  gives the coordinate `quadraticCoordinate` $X_*(T_E)\simeq\mathbb Z$. Under
  [`normOneSeparableEmbeddingCocharacterEquiv`](../../../GroupScheme/Torus/WeilRestrictionNormOneCocharacters.md)
  a cocharacter becomes a pair of integers with sum zero, indexed by the two
  embeddings. So the coordinates at the two embeddings are opposite
  (`quadraticCoordinate_of_ne`).
* `exists_galois_moves` produces a Galois automorphism $\sigma$ of $\Omega$
  with $\sigma i\neq i$. Viewing $\Omega$ as an $E$-algebra through $i$, it
  lifts the other embedding to an $F$-automorphism of the normal extension
  $\Omega/F$ with `AlgHom.liftNormal`.
* `toNormOne` transports $X_*(T_1)$ to $X_*(T_E)$ along $T_1\simeq T$ and
  `e`. It is Galois-equivariant (`toNormOne_galois`), by
  `a.corootMap_galois` and
  `cocharacterLattice.galoisRepresentation_postcompose`. The coordinate
  `normOneCoordinate i` $:X_*(T_1)\simeq\mathbb Z$ is `toNormOne` followed
  by `quadraticCoordinate` at $i$.
* By `quadraticCoordinate_action`, $\sigma$ turns the coordinate at $i$
  into the coordinate at $\sigma^{-1}i$. This gives the action of
  Labesse–Langlands, case (b): the coordinate is unchanged when $\sigma i=i$
  (`normOneCoordinate_fixed`) and negated otherwise
  (`normOneCoordinate_moved`). Since the coordinate is injective, the moving
  $\sigma$ acts on $X_*(T_1)$ by $x\mapsto -x$ (`scAction_moved`).
* Ellipticity (`isEllipticTorus_normOne`): if an integral linear form $f$ is
  invariant, then $f(x)=f(-x)=-f(x)$, so $f=0$.

### The two signs

* `unitsSign : ℤˣ →* ℂˣ` views a sign as a complex unit. It is injective and
  each sign is its own inverse.
* For a sign $u$, `signCharacter i u` is the character
  $x\mapsto u^{w(x)}$, where $w$ is `normOneCoordinate i`. It is
  Galois-fixed (`signCharacter_mem`): the moving elements replace $w$ by
  $-w$, and $u^{-w}=u^{w}$. Since the Kottwitz group is everything, these
  characters define a homomorphism `signToKottwitz i : ℤˣ →* kottwitzGroup a`.
* A character of $X_*(T_1)\simeq\mathbb Z$ is determined by its value at the
  generator $g=w^{-1}(1)$: $\kappa(x)=\kappa(g)^{w(x)}$
  (`eq_generator_zpow`). For a fixed character, applying a moving $\sigma$
  gives $\kappa(g)^{-1}=\kappa(g)$. So $\kappa(g)^2=1$ and $\kappa(g)$ is a
  sign (`exists_unitsSign_eq`). Hence `signToKottwitz i` is bijective
  (`signToKottwitz_bijective`). It is injective by evaluation at $g$.
* `kottwitzSign i : kottwitzGroup a ≃* ℤˣ` is the inverse multiplicative
  equivalence. `kottwitzSign_eval` gives
  $\kappa(x)=\varepsilon(\kappa)^{w(x)}$ in $\mathbb C$. If $\kappa\neq 1$
  then $\varepsilon(\kappa)=-1$, so $\kappa(x)=1$ exactly when $w(x)$ is
  even (`kottwitzSign_parity`).

## The final theorem

`normOne_kottwitzGroup` collects these results for the given data.
Ellipticity, the trivial dual centre, `kottwitzGroup a = ⊤` and the
bijectivity of `torusToKottwitz` come from the lemmas above. The cardinality
two is `Nat.card` of `ℤˣ`, through `kottwitzSign` at some embedding. For
every embedding $i$, the coordinate, the sign isomorphism, the moving Galois
element, the action, the evaluation formula and the parity are
`normOneCoordinate i`, `kottwitzSign i`, `exists_galois_moves`,
`normOneCoordinate_fixed` and `normOneCoordinate_moved`, `kottwitzSign_eval`
and `kottwitzSign_parity`.

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`,
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §2, p. 729, case (b), for the sign action on the cocharacters of the
  norm-one torus.
* Kottwitz, *Stable trace formula: elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`,
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §4.6, p. 379, and §6.5, p. 382, for the Kottwitz group and its
  realization on the dual of the preimage torus.
