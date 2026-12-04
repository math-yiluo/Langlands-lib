# The Plancherel realization at the integral compact of `GL_n`

`generalLinearSourcePlancherelRealizationReduction` proves
`GeneralLinearSourcePlancherelRealizationReductionStatement`. Fix the field
`F`, the dimension `n` and the reference cocharacter `ν`. The proof uses
`generalLinearPacketCompact` for the open subgroup `K` of integral points,
its compactness, its special vertex and the dynamic parabolic products.
`generalLinearIntegralCompact` gives the special compact properties and the
minimal Iwasawa pair at the same subgroup. The group `GL_n` over `F` has
a closed matrix representation on `Fin (N + 1)` by
`exists_isClosedSubgroup_fin_succ`. `rationalCompactHeightAdaptation`
conjugates this representation so that its integral subgroup contains `K`.

For each semistandard Levi model, the proof chooses a split component by
`exists_isSplitComponent`. The source quotient Haar measure
`sourceQuotientHaar` is invariant under inversion and gives mass one to
the image of the compact trace. `CompactData.atMinimalIwasawa` supplies
the compact pictures, and `CocharacterPresentation.ofCoverage` gives the
dynamic presentations. `WeylSectionComparisonData.atSourceCompact` uses
these choices with the same compact and measure normalizations.
`packetsAtCompact` uses the parabolic product equalities for `K` to give
the packet data. `finiteIndex_splitValuationImage_of_isSplitComponent`
supplies the index finiteness at each Levi.

The proof applies `GeneralLinearSourcePlancherelStatement` to these choices.
The Schwartz membership, tempered induction and square-integrable weight
proofs from that application supply the corresponding fields of
`RationalSourceFourierData`. The isometry and the character formula are
the assertions at these data. `rationalSemistandardDensitySign` supplies
nonnegativity and dense positivity of the density. With the inverse-on-image
assertion, `invariantSynthesis_injective` and
`fourierFamily_invariantSynthesis` give injectivity and the Fourier identity
in the full dependent product. Surjectivity gives bijectivity and, by
`fourierInversion_of_synthesisSurjectivity`, the invariant finite-support
lift of each Schwartz function and its reconstruction.

The general orbit finiteness premise gives the local statement for `GL_n`
by `rationalLocalDiscreteSeriesOrbitFiniteness_of_global` and the one for
the semistandard Levis by `allLeviOrbitFiniteness_of_global`. The compact
picture gives `G = PK` for every semistandard parabolic.
`rationalSemistandardNormalLevelFixedComparison_of_factorization` gives the
normal-level fixed-vector comparison from these factorizations. That
comparison, the finite semistandard index set and the Levi finiteness give
finiteness of the compact-fixed spectral index sets by
`finite_rationalSemistandardThetaFixed`.

In Waldspurger's terms, the conclusions are Theorem VII.2.5 (`κ` is an
isometry onto its image and `ψ_{κ(ψ)} = ψ`), Theorem VIII.1.1 (`κ` is
surjective, hence bijective) with its equivalent forms (1)–(2) and (3)
(the Fourier and character inversion statements), Theorem VIII.1.2 for
`GL_n` and for every semistandard Levi, and Remark VIII.1.3 (i)
(finiteness of `Θ^H` for every compact open subgroup `H`).

Waldspurger (2003), literature ID `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
I.1, printed p. 240, VI.3.1, printed p. 302, and VII.2.5 and VIII.1,
printed pp. 320–321. [DOI](https://doi.org/10.1017/S1474748003000082)
