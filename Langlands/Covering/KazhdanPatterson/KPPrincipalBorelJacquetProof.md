# The Weyl filtration of the Borel Jacquet module of a genuine principal series

`Langlands.KazhdanPatterson.kpPrincipalBorelJacquet` proves
`Langlands.KazhdanPatterson.KPPrincipalBorelJacquetStatement` at universe
`u`: the normalized-coinvariant form of Kazhdan–Patterson Proposition
I.2.1. With the assumptions of that statement, and any lifts \(g_w\) of the
permutation matrices to the cover, the normalized Borel Jacquet module
\(J\) of the genuine principal series of \(P\) has a finite filtration
whose steps are indexed bijectively by the Weyl group, with simple graded
factors isomorphic to the genuine torus representations \(\tau_w\) of the
Weyl-twisted data at the lifts \(g_w\). When the central character is
regular, \(J\) is isomorphic to the direct sum of the \(\tau_w\).

## Proof

1. *The Jacquet module as in the geometric lemma.* `kpBorelCoverDatum`
   gives the lifted upper triangular Borel subgroup with its semidirect
   decomposition. `kpNormalizedJacquet` is the normalized localization
   of the standard split Borel triple at the trivial radical character.
   On underlying smooth representations it agrees definitionally with
   the Jacquet functor `Aubert.General.jacquetFunctor` of this
   decomposition: both take trivial-character coinvariants and twist by
   the inverse half modulus. For the trivial radical character, `normalizedInductionIso`
   identifies the genuine principal series with normalized parabolic
   induction of the torus representation \(\tau\) of \(P\), by the identity
   on induced functions; the radical is unimodular
   (`kpBorelRadical_isUnimodularModulus`). Applying the Jacquet functor
   gives an isomorphism of \(J\) with the Jacquet module of the induced
   representation.
2. *The filtration.* `exists_kpBorelOrderedDoubleCosets` orders the
   double cosets of the covered Borel subgroup, with open initial unions,
   by \(\mathrm{Fin}\ m\), with representatives \(x_i\) over the
   permutation matrices of \(e(i)\) for a bijection \(e\) from
   \(\mathrm{Fin}\ m\) to the Weyl group. The geometric lemma gives the
   filtration `jacquetObjectFiltration` of the Jacquet module of the
   induced representation, and `LengthTwo.transport` moves it to \(J\)
   along the isomorphism of step 1; `equivTransportGradedEquiv` compares
   the graded factors.
3. *The graded factors.* By `jacquetGradedIso` the \(i\)-th graded factor
   is \(\tau\circ\operatorname{Ad}(x_i^{-1})\), where
   \(\operatorname{Ad}(x_i^{-1})(l) = x_i^{-1} l x_i\) on the covered
   torus. The covered torus is of Heisenberg type
   (`isHeisenbergType_leviPreimage_singletons`), the maximal commutative
   subgroup of \(P\) is Lagrangian, and genuineness makes the character
   injective on the coefficients. So \(\tau\) is irreducible
   (`isIrreducible_smoothInduced_lagrangian`), and so is its pullback
   along the surjective conjugation (`leviConj_surjective`). The centre
   acts on \(\tau\) through the central character of \(P\)
   (`smoothInduced_lagrangian_apply_of_mem_center`). Hence the centre
   acts on the pullback through the Weyl pullback of that character,
   which by `kpWeylTwist_eq` and `centralCharacter_weylTwist` is the
   central character of the Weyl twist of \(P\) at the prescribed lift
   \(g_{e(i)}\): conjugation on the centre depends only on the Weyl
   element. Smooth Stone–von Neumann
   (`nonempty_equiv_stoneVonNeumannRepresentation`, together with
   `smoothInducedLagrangianEquiv`) identifies the factor with
   \(\tau_{e(i)}\), the genuine torus representation of that twist.
   Irreducibility of \(\tau_{e(i)}\), by the same Lagrangian argument,
   passes along this equivalence (the private lemma
   `isIrreducible_of_equiv`), so the factors are simple.
4. *The regular case.* For regular data the Weyl central characters
   are pairwise distinct (`eq_of_kpWeylTwist_eq_kpWeylTwist`).
   `splitting_of_distinct_centralCharacters` and
   `iSup_centralCharacterSpace_eq_top` show that the scalar
   central-character spaces of the Jacquet module of the induced
   representation are independent, span it, and are isomorphic to the
   respective graded factors, hence to the \(\tau_{e(i)}\). Reindexed
   along \(e\), they are indexed by the Weyl group and form an internal
   direct sum. The private construction `directSumEquivOfInternal`
   turns an internal direct sum of subrepresentations, with
   equivariant equivalences from given smooth representations, into an
   equivariant isomorphism from the external direct sum: the sum of the
   inclusions composed with the summand equivalences. Applied to the
   \(\tau_w\) and composed with the isomorphism of step 1, it gives
   \(J\cong\) `SmoothRep.directSum` of the \(\tau_w\).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS
59 (1984), §I.2, Proposition I.2.1, printed p. 61 (PDF p. 28). Their proof
is one line: the result is a variant of the geometric lemma of Bernstein
and Zelevinsky, *Induced representations of reductive p-adic groups I*
(1977), 2.12, and follows from Theorem 5.2 there; the direct sum
statement is "then immediate". The Lean proof follows this route with the
covering-group orbit calculation and supplies the regular case by the
central-character splitting of the filtration. The source writes
unnormalized coinvariants with the inducing half modulus; it cancels
against the inverse half modulus of normalized Jacquet restriction.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
