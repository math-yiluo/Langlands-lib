# Intertwiners between genuine principal series

`Langlands.KazhdanPatterson.kpPrincipalSeriesHom` proves
`Langlands.KazhdanPatterson.KPPrincipalSeriesHomStatement` at universe `u`.
With the assumptions of that statement, the space of maps from the genuine
principal series of \(\omega'_1\) to that of \(\omega'_2\) has complex rank at
most one. It has rank one exactly when \(\omega_2\) is a Weyl twist of
\(\omega_1\), where \(\omega_i\) is the restriction to the centre of the
covered torus.

## Proof

1. `kpBorelCoverDatum` uses the topology of the local splitting and the
   canonical section over the upper unipotent subgroup. Its semidirect
   decomposition comes from `ClosedSemidirect.Triple.isSemidirectDecomposition`
   in `CoverStandardFamily`. Write \(\tau_i\) for the smooth torus
   induction of \(\omega'_i\). For trivial radical
   character, `normalizedInductionIso` identifies the underlying smooth
   principal series with \(i_P^G(\tau_i)\), using unimodularity of the
   lifted unipotent radical. `rank_hom_normalizedInduction` applies
   Frobenius reciprocity to identify the rank in the proposition with that
   of \(\operatorname{Hom}_M(r_P^G(i_P^G\tau_1),\tau_2)\).
2. `exists_kpBorelOrderedDoubleCosets` gives lifts \(x_i\) of permutation
   matrices in an order with open initial unions. The geometric lemma
   identifies the \(i\)-th quotient with
   \(\tau_1\circ\operatorname{Ad}(x_i^{-1})\) by `jacquetGradedIso`.
   The centre acts on \(\tau_i\) through \(\omega_i\), so the central
   character of the \(i\)-th quotient is `kpWeylTwist` of \(\omega_1\) by
   the corresponding lift. To prove that these characters are distinct,
   `eq_of_kpWeylTwist_eq_kpWeylTwist` precomposes equality of the twists for
   \(x,y\) with the inverse conjugation used in the twist for \(y\).
   The resulting twist by \(y^{-1}x\) fixes \(\omega_1\), and regularity
   forces the permutations for \(x\) and \(y\) to coincide.
3. If no quotient has central character \(\omega_2\),
   `rank_jacquet_hom_eq_zero` gives rank zero. If a quotient does have
   that character, `rank_jacquet_hom_eq_graded` identifies the rank with
   that of the maps from this quotient. The covered torus is of Heisenberg
   type and the maximal commutative subgroup is Lagrangian. Genuineness
   gives injectivity on the coefficient image. The torus induction
   \(\tau_1\) is irreducible by `isIrreducible_smoothInduced_lagrangian`,
   and so is its pullback by the surjective torus conjugation.
   `rank_intertwiningMap_smoothInduced` applies Stone–von Neumann and
   Schur to this irreducible representation with central character
   \(\omega_2\), giving rank one.
4. The enumeration contains every permutation and `kpWeylTwist_eq` makes
   the twist independent of the chosen lift. Existence of a matching
   quotient is therefore equivalent to the existential condition of
   the proposition.

Kazhdan and Patterson state the result in *Metaplectic forms* (1984),
Proposition I.2.2, printed p. 61, with the proof on p. 62 invoking I.2.1
and Bernstein and Zelevinsky, *Induced representations of reductive p-adic
groups I* (1977), §1.9(a), (b). The Lean proof computes the normalized
successive quotients using their geometric lemma (Theorem 5.2) with the
covering-group orbital calculation. The modulus cancellation for finite
central covers is discussed by Kaplan and Szpruch (2023), §3, printed
p. 4369. The torus-induction argument uses the Heisenberg structure of
the covered torus established from the general cocycle hypotheses.
