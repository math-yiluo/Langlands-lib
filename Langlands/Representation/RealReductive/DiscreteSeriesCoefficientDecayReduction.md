# DiscreteSeriesCoefficientDecayReduction

The module proves
`Langlands.RealReductive.DiscreteSeriesCoefficientDecayReductionStatement R`
as the theorem
`Langlands.RealReductive.discreteSeriesCoefficientDecayReduction`: the
existence statement for the discrete series (`DiscreteSeriesExistenceStatement`,
S6.1 of the design note `notes/representation/real-reductive-groups-design.md`)
and the Schwartz estimate for square-integrable coefficients
(`SquareIntegrableCoefficientDecayStatement`) imply the decay of the
\(K\)-finite coefficients of discrete series (`DiscreteSeriesCoefficientDecayStatement`,
S6.7).

The second hypothesis, `SquareIntegrableCoefficientDecayStatement`, is a
published statement of the Library and is assumed here, not proved. It is the
form, for matrix coefficients on \(^{0}G\) of a linear real reductive group of
inner type, of Harish-Chandra, *Discrete series for semisimple Lie groups II*
(Acta Math. 116, 1966), §33, Lemma 65 and its Corollary 1, printed p. 77: a
\(K\)-finite, \(Z(\mathfrak g_{\mathbb C})\)-finite function in \(L^2(G)\)
lies in the Schwartz space \(\mathcal C(G)\). Its conclusion is the finiteness
of the seminorms of order zero of \(\mathcal C(G)\) (same source, §9, printed
p. 19), which is the conclusion of S6.7.

## Proof of the reduction

Assume S6.1 and the Schwartz estimate, let `R` be of inner type, and let
\(\pi\) be an irreducible discrete series (`IsDiscreteSeries R π μ`: unitary
on \(^{0}G\) with square-integrable \(K\)-finite coefficients) with
\(\pi(a)=\chi(a)\) for \(a\in A_G\), \(\chi\) continuous. Let \(x,y\) be
\(K\)-finite vectors and \(r\ge 0\).

1. The second part of S6.1, applied to \(\pi\) (irreducible, discrete series,
   with the continuous scalar \(A_G\)-action), gives a Harish-Chandra module
   `(ρ, dπ)` of \(\pi\) (`IsHarishChandraModuleOf`) with an infinitesimal
   character.
2. \(\pi\) is admissible for \(K\)
   (`IsAdmissibleLC π.toFrechet.action R.maximalCompact`), by
   `isAdmissibleLC_of_isUnitaryOnZeroGroup` (module
   `DiscreteSeriesInfinitesimalCharacterReductionProof`), which needs no
   continuity of \(\chi\). Its proof composes \(\pi\) with the projection
   \(G\to{}^{0}G\) of the direct product \(G={}^{0}G\times A_G\)
   (`splitComponentProduct`, S1.4; Borel and Wallach, *Continuous Cohomology,
   Discrete Subgroups, and Representations of Reductive Groups*, second
   edition (2000), §0.3.2, printed p. 5), obtains an irreducible unitary
   representation of \(G\) that agrees with \(\pi\) on \(K\), and applies the
   admissibility of irreducible unitary representations
   (`RealReductiveGroup.isAdmissible_of_isIrreducible_isUnitary`; Wallach,
   *Real Reductive Groups I* (1988), Theorem 3.4.10, printed p. 85).
3. Hence the \(K\)-finite vectors of \(\pi\) are smooth
   (`kFiniteVectors_le_smoothVectorsFrechet`; Knapp, *Representation Theory
   of Semisimple Groups* (1986), Proposition 8.5, printed p. 208), and \(y\)
   lies in the Harish-Chandra space `harishChandraSpace R π.toFrechet`.
4. \(\pi\) preserves the inner product on \(K\), since \(K\le{}^{0}G\)
   (`RealReductiveGroup.maximalCompact_le_zeroGroup`) and \(\pi\) is unitary
   on \(^{0}G\).
5. `dπ` agrees with the derivative of \(\pi\) on \(1\otimes\mathfrak g\): the
   second component of `IsHarishChandraModuleOf`.
6. \(y\) is \(Z(\mathfrak g_{\mathbb C})\)-finite for `dπ`, by
   `isEnvelopingCenterFinite_of_hasInfinitesimalCharacter` (module
   `InfinitesimalCharacterCenterFinite`) and step 1.
7. The coefficient \(g\mapsto\langle x,\pi(g)y\rangle\) is in
   \(L^2(^{0}G,\mu)\), by the second component of `IsDiscreteSeries`.

These are the hypotheses of `SquareIntegrableCoefficientDecayStatement`,
whose conclusion is that of S6.7 for the same vectors, measure and \(r\).
