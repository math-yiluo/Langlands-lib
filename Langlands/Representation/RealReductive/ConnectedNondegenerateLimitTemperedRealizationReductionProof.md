# Proof of the reduction to tempered realizations

The module proves `ConnectedNondegenerateLimitTemperedRealizationReductionStatement`
as `connectedNondegenerateLimitTemperedRealizationReduction`: the statement
`ConnectedNondegenerateLimitTemperedRealizationStatement` implies
`ConnectedNondegenerateLimitTemperedStatement`. On the way it proves one
general lemma, `exists_linearIsometryEquiv_of_harishChandraEquiv`.

## Unitary equivalence from an isomorphism of Harish-Chandra modules

`exists_linearIsometryEquiv_of_harishChandraEquiv`: let \(\pi\) and \(\tau\)
be unitary Hilbert representations of a linear real reductive group \(G\), with
\(\pi\) irreducible and admissible, and let
\(S:\mathrm{HC}(\pi)\to\mathrm{HC}(\tau)\) be a linear isomorphism of their
Harish-Chandra spaces (`harishChandraSpace`, the smooth \(K\)-finite vectors)
commuting with the canonical actions of \(K\) (`harishChandraKAction`) and of
\(\mathfrak g_{\mathbb C}\) (`harishChandraLieAction`). Then there is a linear
isometric isomorphism \(U\) of the Hilbert space of \(\pi\) onto that of
\(\tau\) with \(U\pi(g)=\tau(g)U\) for all \(g\in G\). This is the argument of
Wallach (1988), Theorem 3.4.11, printed pp. 85–86, by which infinitesimally
equivalent irreducible unitary representations are unitarily equivalent.

The Lean proof:

1. The Harish-Chandra module of \(\pi\) is irreducible and admissible as a
   \((\mathfrak g,K)\)-module (`isIrreducibleGKModule_of_isHarishChandraModuleOf`,
   `isAdmissibleGKModule_of_isHarishChandraModuleOf`).
2. The inner products of \(\pi\) and \(\tau\) restrict to \(K\)-invariant
   positive forms \(b_1\), \(b_2\) on the two Harish-Chandra spaces
   (`hilbertForm`), and the elements \(1\otimes Y\), \(Y\in\mathfrak g\), act
   skew-adjointly for them (`hilbertForm_skew`); these elements span
   \(\mathfrak g_{\mathbb C}\) (`span_range_one_tmul_eq_top`).
3. Schur's lemma for invariant forms,
   `Archimedean.InvariantPairing.exists_pos_form_eq_of_intertwiner`, applied
   to the injective intertwiner \(S\), gives a real \(c>0\) with
   \(b_2(Sy,Sy')=c\,b_1(y,y')\) for all \(y,y'\).
4. With \(a=c^{-1/2}\), the map \(e_2=S\circ(a\,\cdot)\) is an isomorphism of
   \(\mathrm{HC}(\pi)\) onto \(\mathrm{HC}(\tau)\) that intertwines the actions
   and carries \(b_1\) to the inner product of \(\tau\). So \((\tau,e_2)\) and
   \((\pi,\mathrm{id})\) are unitary globalizations of the same
   Harish-Chandra module with the same form \(b_1\)
   (`IsUnitaryGlobalization'`).
5. Uniqueness of unitary globalizations of a finitely generated admissible
   module (`exists_linearIsometryEquiv_of_isUnitaryGlobalization'`, with the
   finite generation from `isFinitelyGeneratedGKModule_of_isIrreducibleGKModule`)
   gives the intertwining isometric isomorphism \(U\).

## The reduction

`connectedNondegenerateLimitTemperedRealizationReduction`: let \(\delta\) be a
limit of discrete series with nondegenerate data of a connected group that is
unitary in its given inner product. The realization statement gives an
irreducible unitary tempered \(\delta_0\) and an isomorphism \(S\) of the
Harish-Chandra module of \(\delta\) onto that of \(\delta_0\)
(`GKModule.IsEquivalent`). An irreducible unitary representation is admissible
(`RealReductiveGroup.isAdmissible_of_isIrreducible_isUnitary`), so the lemma
above, applied to \(\delta_0\), \(\delta\) and \(S^{-1}\), gives a unitary
equivalence of \(\delta_0\) with \(\delta\), and `IsTempered.of_linearIsometryEquiv`
carries temperedness from \(\delta_0\) to \(\delta\).
