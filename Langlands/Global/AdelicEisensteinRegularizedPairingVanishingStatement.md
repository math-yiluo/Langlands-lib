# Regularized Levi integrals of two Eisenstein series vanish in general position

`Langlands.Global.EisensteinRegularizedPairingVanishingStatement` states
Lapid's Proposition 5 for the Levi of a standard parabolic \(Q\), in the
form used to evaluate \(J_1(T,\omega)\) at \(\omega=0\). For a pair of
relative Eisenstein series induced from square-integrable forms, at
least one source parabolic is proper in \(Q\). In general position the
regularized Levi integral is defined at \(\omega=0\) and its value is
zero. For \(Q=G\) this gives the imaginary-parameter case of the
proposition.

## Data and conclusion

The group, reflection data, compact and representation data are those of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`. The standard
indices `SQ`, `S₁`, `S₂` give \(Q,Q_1,Q_2\), with \(Q_1,Q_2\subseteq Q\).
The condition `S₁ ≠ SQ ∨ S₂ ≠ SQ` expresses properness. The inducing
functions satisfy `IsSquareIntegrableInducedForm` at the given \(K\).

For each source the statement takes a `NestedLeviParabolic` presentation,
a pointwise meromorphic continuation `Eⱼ` and a holomorphy domain `Dⱼ`.
The continued function agrees with the absolutely summable relative
coset sum `tⱼ.relativeEisensteinSeries` for a sufficiently regular
intrinsic parameter, measured in the Levi by
`intrinsicNestedParameterEquiv`. In each real linear parameter chart,
the preimage of `Dⱼ` under `imaginaryParameter` is open and dense. At
imaginary parameters in `Dⱼ` the value is automorphic on
\(U_Q(\mathbb A)M_Q(F)\backslash G(\mathbb A)\). This formulation applies
to the holomorphic parameters of the supplied continuations. The
all-imaginary-axis form of `RelativeEisensteinImaginaryContinuationStatement`
also supplies these domain, regularity and automorphy hypotheses.

In real coordinates \(y=(y_1,y_2)\), the parameters are
\(\mu_j=i e_j(y_j)\). The set `Y` consists of pairs whose restrictions
to the maximal split torus differ by an element of
`relativeRootSpanReal`. This expresses equality of the
\(\mathfrak a_G\)-components. The conclusion supplies a set `Z` with
`IsClosed (Y ∩ Z)` and `Y ⊆ closure (Y \ Z)`. These conditions make its
trace on `Y` closed with empty relative interior. Each compact set `C`
has a single threshold `c₀` for all \(y\in C\setminus Z\) with
\(\mu_j\in D_j\). The threshold precedes the choice of \(y\), the measure,
the weight, the central exponents and the truncation point. The set `Z`
precedes `C` and is independent of truncation.

For any Haar measure on \(M_Q(\mathbb A)\), real character coordinates
and continuous compactly supported weight, the conclusion uses
`ArthurTruncation.HasRegularizedLeviTruncatedInnerProduct`. Its last two
arguments are the zero functional and the scalar zero. The exponents
`x₁` and `x₂` in this predicate are those satisfying the displayed
split-central covariance of the two continued functions along \(Q\).
The integrand uses the corresponding factor \(m^{-x_1-\overline{x_2}}\)
and the weight on the real character coordinates. This is the Library's
weighted realization of the integral averaged over \(K\).

## Relation to Lapid's proof

The intrinsic inducing slice is
\(m\mapsto\delta_Q(m)^{-1/2}\psi_j(mk)\), as in
`normalizedLeviValue`. The relative series restricted to \(mk\) is the
intrinsic Levi series of that slice times \(\delta_Q(m)^{1/2}\). The
factor is one on \(M_Q(\mathbb A)^1\). Compact finiteness puts the
normalized slices in a finite-dimensional span, so one can work with a
finite basis. The Levi comparison uses the intrinsic Iwasawa compact.

Lapid's proof uses invariance of the regularized pairing and generic
separation of the two induced families when one source is proper.
Definedness is checked via the possible pole equations in §5.2.
The condition for a pole is of the form
\(\langle \omega+\Lambda+\overline{\Lambda'},\varpi^\vee\rangle=0\),
where the exponents are normalized for the chamber integral. In the
constant-term expansion, the Weyl element transports both the parameter
and the inducing exponent. A projected term has label
\([w(\mu_j+\kappa)]_R\), with \(\kappa\) an exponent of the inducing
constant term. At a fundamental coweight the resulting paired affine
form varies with the imaginary parameters, or the real part is strictly
negative by the exponent signs of Lemma 6. This is the general-position
argument at \(\omega=0\).

In §7 the terms of \(J_1(T,\omega)\) indexed by \(Q,w,w'\) contain these
Levi integrals times explicit factors. A proper source occurs for the
terms with \(w\notin\Omega(P,Q)\) or \(w'\notin\Omega(P',Q)\). Their
vanishing gives the restriction to full-source terms used in evaluating
\(J_1(T,0)\). The Weyl parameter maps preserve the common ambient
central coordinate, which explains the closed trace condition on `Y`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series*, Clay Math. Proc. 13 (2011), pp. 309–331.
  Section 5.2, printed p. 320, gives the regularized integral and pole
  equations. Section 6, printed pp. 321–323, gives Proposition 4,
  Lemma 6, Corollary 2 and Proposition 5. Section 7, printed p. 324,
  applies Proposition 5 in the Levi. The volume PDF page is the printed
  page plus 9.
- H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*,
  J. Amer. Math. Soc. 12 (1999), pp. 173–240. Section 12, printed
  pp. 207–208, defines the regularized pairing on the nonresonant
  exponent domain and its compact average in the Levi. The
  sesquilinear convention applies the bilinear pairing to a conjugated
  second function. [Journal PDF](https://www.math.columbia.edu/~hj/S0894-0347-99-00279-9.pdf#page=35)
