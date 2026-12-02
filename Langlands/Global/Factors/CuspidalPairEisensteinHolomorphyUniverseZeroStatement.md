# Continuation and imaginary-axis holomorphy of the generic coefficient for a cuspidal pair, for number fields in `Type`

Module `Langlands.Global.Factors.CuspidalPairEisensteinHolomorphyUniverseZeroStatement`
defines the proposition

```lean
def Langlands.Global.CuspidalPairEisensteinHolomorphyUniverseZeroStatement : Prop :=
  CuspidalPairEisensteinHolomorphyStatement.{0}
```

It gives no proof. The value is the instance at universe `0` of the
universe-polymorphic proposition
`Langlands.Global.CuspidalPairEisensteinHolomorphyStatement.{u}` of the module
`Langlands.Global.Factors.CuspidalPairEisensteinHolomorphyStatement`
([CuspidalPairEisensteinHolomorphyStatement.md](CuspidalPairEisensteinHolomorphyStatement.md)).
That proposition has one universe parameter, the universe of the number
field. So the only difference is that `F` ranges over `Type` instead of
`Type u`. The module changes neither the polymorphic proposition nor any
definition it uses.

## Statement

Unfolding the definition, the proposition says the following. Let `F : Type`
be a number field with `[CompactSpace (AdeleQuotient F)]`, and let
`r t : ℕ`. Let `T : CuspidalOperatorRealization F r` and
`T' : CuspidalOperatorRealization F t` be actual cuspidal realizations with
`HasUnitaryCentralCharacter T` and `HasUnitaryCentralCharacter T'`. Let
`ψ : AddChar (Adeles F) ℂ` satisfy `IsStandardAdditiveCharacter F ψ`, and
let `φ` satisfy `CuspidalPairEisenstein.IsSection T T' φ`. Then there is
`Ec : ℂ → ℂ` with all three properties:

1. `MeromorphicOn Ec Set.univ`;
2. `AnalyticAt ℂ Ec (y * Complex.I)` for every `y : ℝ`;
3. there is `σ : ℝ` with
   `Ec s = CuspidalPairEisenstein.coeff (r := r) (t := t) ψ φ s` for every
   `s : ℂ` with `σ < s.re`.

The objects are those of the polymorphic proposition, taken for `F : Type`:

- `IsSection T T' φ` says that `φ` is a section of the normalized induced
  representation from \(\pi\otimes(\pi')^\vee\) on the upper block parabolic
  \(P=MU_P\) of type \((r+1,t+1)\) of \(\mathrm{GL}_N\), \(N=r+t+2\), where
  \(\pi\), \(\pi'\) are the cuspidal representations realized by `T`, `T'`
  and \((\pi')^\vee\) is the actual contragredient;
- `coeff ψ φ s` is the integral
  \(\int_{N_0(F)\backslash N_0(\mathbb A_F)}E(\phi,s,n)\,\overline{\psi_{N_0}(n)}\,dn\)
  over the compact quotient of the upper unitriangular group, for the
  normalized quotient measure, of the unconditional Eisenstein sum
  `eisensteinSeries F φ s` of the twisted section
  \(\phi\cdot\delta_P^{s/N}\) (`heightPower`).

These definitions and their conventions are explained in
[CuspidalPairEisensteinSeries.md](CuspidalPairEisensteinSeries.md). Neither
the convergence of the sum nor the integrability of the integrand is a
hypothesis: the Lean sum is zero where its terms are not summable and the
Lean integral is zero where the integrand is not integrable. Condition 3
uses `coeff` only on a right half-plane. In the source the series converges
absolutely for \(\operatorname{Re}s>N/2\), so condition 3 compares `Ec`
with the true coefficient there. Mathlib's `MeromorphicOn` does not
constrain the values of `Ec` at its poles; condition 2 concerns the actual
values of `Ec` near every point of the line \(\operatorname{Re}s=0\).

The parameter is normalized so that the twist is \(\delta_P^{s/N}\). It
corresponds to \(z=s/N\) in Shahidi (1981), §5, and the line
\(\operatorname{Re}s=0\) is the unitary axis because the central characters
are unitary and the sections are normalized. The page of the polymorphic
proposition derives this.

## Why the instance for `F : Type` is stated separately

The polymorphic proposition quantifies over number fields in every universe.
Its Markdown gives two routes to it. The route through the general
group-scheme statements of the Library uses
`Langlands.Global.EisensteinImaginaryAxisHolomorphyStatement` (module
`Langlands.Global.AdelicEisensteinImaginaryHolomorphyStatement`). That
proposition quantifies over `F : Type` only, because its definition of
square-integrable inducing data (`IsSquareIntegrableInducedForm`, module
`Langlands.Global.AdelicSquareIntegrableInducedForms`) is made for
`F : Type`. On that route the conclusion is reached for `F : Type`; a
number field in another universe needs, in addition, a transport of all
the data along an isomorphism with a number field in `Type` (step 5 of that
route in the page of the polymorphic proposition). The present proposition
is the part that does not involve that transport.

The Library relates the instance to other results at universe `0` as
follows.

- `Langlands.Global.CuspidalPairEisenstein.cuspidalPairEisensteinHolomorphyReduction`
  (module `Langlands.Global.Factors.CuspidalPairEisensteinHolomorphyReduction`)
  proves, for each universe `u`,
  `CuspidalPairEisensteinJointContinuationStatement.{u} → CuspidalPairEisensteinHolomorphyStatement.{u}`,
  by integrating the denominator-cleared family of the premise over the
  compact quotient \(N_0(F)\backslash N_0(\mathbb A_F)\). At `u = 0` its
  conclusion is the present proposition.
- `Langlands.Global.CuspidalPairEisenstein.cuspidalPairEisensteinJointContinuationFromGeneral`
  (module
  `Langlands.Global.Factors.CuspidalPairEisensteinJointContinuationFromGeneralStatements`)
  proves `CuspidalPairEisensteinJointContinuationStatement.{0}` from
  `EisensteinMeromorphicContinuationStatement.{0}`,
  `EisensteinJointRootHyperplaneStatement.{0}` and
  `EisensteinImaginaryAxisHolomorphyStatement`.

The instance is used in the same way as the polymorphic proposition, for
number fields in `Type`:
`Langlands.Global.cuspidalPairBoundaryNonvanishingEnlarged_of_eisenstein`
(module `Langlands.Global.Factors.CuspidalPairEisensteinDerivation`)
takes `CuspidalPairEisensteinHolomorphyStatement.{u}` and the coefficient
factorization `CuspidalPairEisensteinCoefficientStatement.{u, uQ}` at the
same field universe `u`, on the way to
`CuspidalPairBoundaryNonvanishingStatement.{u, uQ}`. With `u = 0` its
holomorphy premise is the present proposition. At each imaginary parameter
\(s_0\), the factorization supplies a section with a numerator \(c\)
analytic and nonzero at \(s_0\). The continued identity
\(c(s)=L(1+s)E_c(s)\), with \(L\) the partial \(L\)-function for the
enlarged omitted set, gives
\(\operatorname{ord}_{1+s_0} L=-\operatorname{ord}_{s_0} E_c\leq 0\)
because \(E_c\) is holomorphic at \(s_0\). The choice of a nonzero
Whittaker numerator is the corresponding step in Shahidi (1981), p. 352.

## Source

The mathematical content and the sources are those of the polymorphic
proposition; a number field in `Type` is an arbitrary number field up to
isomorphism.

Shahidi (1981), proof of Theorem 5.1, p. 352, after writing the generic
coefficient \(E_\chi(s;\phi;e;P_{\theta,\mathbb A})\) as a product of local
Whittaker values and the inverse of partial \(L\)-functions, concludes: "by
the compactness of \(U_{\mathbb A}/U_F\) it is clear that the poles of
\(E_\chi(s;\phi;e;P_{\theta,\mathbb A})\) are among those of
\(E(s;\phi;e;P_{\theta,\mathbb A})\), and therefore the theorem follows from
the holomorphy of \(E(it,\phi;e;P_{\theta,\mathbb A})\) for all
\(t\in\mathbb R\)". The proposition records, for the coefficient itself and
for \(G=\mathrm{GL}_N\) with the Levi \(\mathrm{GL}_{r+1}\times\mathrm{GL}_{t+1}\)
and inducing data \(\pi\otimes(\pi')^\vee\) (the case of his Theorem 5.2),
the two facts used in that sentence and the identification with the series
where it converges:

- **Meromorphic continuation** (condition 1). For cuspidal data:
  Mœglin–Waldspurger (1995), IV.1.8 (a), p. 140, with IV.1.9 (c)–(d), p. 140,
  for the smoothness in \(g\) and holomorphy in the parameter of the
  denominator-cleared family, and IV.1.11 (a), p. 141, which places the
  singularities on a locally finite set of root hyperplanes. Each such
  hyperplane meets the line \(s\mapsto\pi\otimes(\pi')^\vee\otimes\delta_P^{s/N}\)
  in at most one point, so the continuation restricted to the line is
  meromorphic in \(s\). For general automorphic data: Bernstein–Lapid
  (2024), Theorem 2.3 (1) and (6), p. 191.
- **Holomorphy on the unitary axis** (condition 2). Mœglin–Waldspurger
  (1995), IV.1.11 (b), p. 141: the Eisenstein series is holomorphic at every
  \(\pi\) with \(\operatorname{Re}\pi=0\). For square-integrable inducing
  data: Lapid (2011), Proposition 6, p. 329.
- **Agreement with the series** (condition 3). Mœglin–Waldspurger (1995),
  II.1.5, pp. 85–86: for cuspidal data the series converges normally, for
  \(g\) in a compact set and locally uniformly in the parameter, when
  \(\operatorname{Re}\lambda-\rho_P\) is in the positive chamber. On the
  line this is \(\operatorname{Re}s>N/2\), Shahidi's region
  \(\operatorname{Re}z>1/2\) (p. 351). There the continuation is the sum
  and its integral over the compact quotient is the actual coefficient.
- **From the series to the coefficient.** Integration over the compact
  quotient \(N_0(F)\backslash N_0(\mathbb A_F)\) carries continuation and
  holomorphy from the denominator-cleared series to the coefficient
  (Shahidi's sentence quoted above).

## References

- F. Shahidi, *On Certain L-Functions*, Amer. J. Math. 103 (1981),
  297–355: Theorem 5.1 and its proof, pp. 351–352.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein
  Series*, Cambridge University Press, 1995: II.1.5, pp. 85–86 (chapter
  file `06.1_pp_78_100_Definitions.pdf`); IV.1.8, IV.1.9 (c)–(d), IV.1.11
  (a)–(b), pp. 140–141 (chapter file `08.1_pp_135_141_The_results.pdf`).
- J. Bernstein and E. Lapid, *On the meromorphic continuation of
  Eisenstein series*, J. Amer. Math. Soc. 37 (2024), 187–234: Theorem 2.3
  (1) and (6), p. 191.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series*, in: On Certain L-Functions, Clay Math. Proc. 13
  (2011), 309–331: Proposition 6, p. 329.
