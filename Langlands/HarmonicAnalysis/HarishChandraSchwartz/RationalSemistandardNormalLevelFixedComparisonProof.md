# Semistandard induced fixed vectors at a normal compact level

This module proves
`Langlands.HarishChandraSchwartz.RationalSemistandardSpecialCompactFixedComparisonStatement`
of `RationalSemistandardThetaFixedFiniteness` as the theorem
`rationalSemistandardSpecialCompactFixedComparison ν K`. Fix an actual
semistandard index `p` with parabolic `P = parabolic p` and literal Levi
`M = levi p`. Let `L` be a compact open level contained in `K` with
`L.subgroupOf K` normal, and let `A` be a smooth complex representation of
`M`. Then:

- if the normalized induction of `A` has a nonzero `L`-fixed vector, then `A`
  has a nonzero vector fixed by `leviLevel p L = M ∩ L`;
- if moreover `L` satisfies `RationalSemistandardLevelProjectionCompatible p L`,
  i.e. the Levi projection maps `P ∩ L` onto `M ∩ L`, the two conditions are
  equivalent.

The field universe `u` and the representation universe `uV` remain
independent, exactly as in the statement.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333
(registered source `waldspurger-2003-plancherel`). Printed p. 240, I.1, gives
`G = PK` for every semistandard parabolic `P` and the special maximal compact
`K`. Printed p. 321, Remarque VIII.1.3, uses the fact that for `H` normal in `K`,
`I_P^G E` has nonzero `H`-fixed vectors if and only if `E` has nonzero
`M ∩ H`-fixed vectors. The Lean proof derives the forward direction from the
factorization alone. For the converse it uses the explicit projection
condition on the level.

## Implemented proof

Of the statement's hypotheses, the proof uses only the factorization
`∀ p g, ∃ x : parabolic p, ∃ k : K, g = x * k`. It introduces connected
reductivity, the maximal split torus, the generic cocharacter, the
special-compact properties and the continuity of the Levi projections, and
does not use them.

1. The private lemma `inducing_fixedVectors_le_leviLevel` takes a vector fixed
   by the normalized inducing representation of `P` (`inducingRepresentation`)
   on `L.comap (parabolic p).subtype`, the parabolic intersection `P ∩ L`, and
   shows that `A` fixes it on `leviLevel p L`. A point `m` of `M ∩ L` also lies
   in `P ∩ L`. The inducing action of `m` is the half-modular scalar
   `HaarModulus.closedHalfCharacter` times `A` applied to the Levi projection
   of `m`. The scalar is `1` by
   `HaarModulus.closedHalfCharacter_eq_one_of_mem_compactOpen`, because `m`
   lies in the compact open `L`. The projection of a Levi point is the point
   itself (`(decomposition p).projection_levi`).

2. `rationalSemistandardNormalLevelFixedComparison_of_factorization K hfactor`
   proves `RationalSemistandardNormalLevelFixedComparison K`. Normality of
   `L.subgroupOf K` gives `K ≤ normalizer L`
   (`Subgroup.normal_subgroupOf_iff_le_normalizer`). After rewriting by
   `normalizedInductionFunctor_obj_representation`, the normalized induction
   is the smooth induction of the inducing representation, and
   `Induction.nontrivial_fixedVectors_smoothInduced_iff`, applied with the
   factorization at `p`, turns a nonzero induced `L`-fixed vector into a
   nonzero `P ∩ L`-fixed vector of the inducing representation. Step 1
   includes that fixed space in `fixedVectors A.representation (leviLevel p L)`,
   which is therefore nonzero.

3. For the adapted equivalence, the projection condition
   `(L.comap (parabolic p).subtype).map (decomposition p).projection = leviLevel p L`
   shows by `Subgroup.mem_map_of_mem` that the projection of every point of
   `P ∩ L` lies in `L`. That is the projection hypothesis of
   `nontrivial_fixedVectors_normalizedInduction_iff`, which is applied with
   `K` as the normalizing subgroup, the same normality and the same
   factorization. Its right side is the literal `M ∩ L` fixed space, which
   unfolds to `leviLevel p L`.

The theorem has no new axioms. Lean reports only `propext`,
`Classical.choice` and `Quot.sound`.
