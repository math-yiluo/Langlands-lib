# The nilradical quotient theorem from its analytic inputs

`CasselmanNilradicalQuotientReductionStatement` is the implication from five
statements to `CasselmanNilradicalQuotientStatement`, input (b) of item S5.3a
of the [real reductive groups design note](../../../notes/representation/real-reductive-groups-design.md).
That conclusion says: for a linear real reductive group of inner type, a
minimal parabolic pair `P` with complexified nilradical `𝔫_ℂ`, and a nonzero
finitely generated admissible `(𝔤_ℂ, K)`-module `X`, the quotient
`X ⧸ 𝔫_ℂ X` is finite-dimensional and `𝔫_ℂ X ≠ X`.

The five hypotheses, in the order of the implication, are:

* `OsborneFiniteGenerationStatement` (S5.3a, input (a)): in inner type and for
  a minimal pair, a finitely generated admissible `X` is finitely generated
  over `U(𝔫_ℂ)`;
* `AlgebraicSubquotientTheoremStatement` (S5.3c): in inner type and for a
  minimal pair, an irreducible `(𝔤_ℂ, K)`-module is the image of a surjective
  intertwiner from a module `W` that embeds, by an injective intertwiner, in
  the Harish-Chandra module of some minimal principal series;
* `SubquotientGlobalizationStatement` (S5.3d): in inner type, a module that is
  such a subquotient of the Harish-Chandra module of an admissible Hilbert
  representation on which `K` acts unitarily is equivalent to the
  Harish-Chandra module of another admissible Hilbert representation on which
  `K` acts unitarily;
* `ChamberExpansionVanishingStatement` (S5.3e): in inner type and for a
  minimal pair, the coefficient polynomials of a normalized chamber expansion
  at one argument vanish when the exponents with a nonzero polynomial lie in a
  finite set minus sums of positive restricted roots and the expansion sums to
  zero, absolutely, on the open positive chamber;
* `CoefficientAsymptoticsStatement`: in inner type and for a minimal pair, a
  function on `G` that is finite under the centre of `U(𝔤_ℂ)` and `K`-bifinite
  has a normalized expansion on the positive chamber with finitely many
  leading exponents, satisfying the growth and integrability criteria, and
  compatible expansions on the standard faces of the chamber.

Universes: `u` is the universe of the ambient algebra, `v` that of the group,
and `w` that of the space of `X`; the conclusion is at `u, v, w`. Each
hypothesis is used at one fixed choice of its universe parameters:

* Osborne's statement at `u, v, w`, for `X` itself;
* the algebraic subquotient theorem at `u, v, w, w`: it is applied to an
  irreducible quotient of `X`, whose space lies in `w`, and the inducing space
  of the principal series is taken in `w` as well;
* the globalization statement at `u, v, max v w, max v w, w`: for a principal
  series with inducing space in `w`, the Hilbert space and the
  Harish-Chandra module (`MinimalPrincipalSeriesData.HarishChandraModule.toGKModule`)
  lie in `max v w`, and so do the module `W` and the Hilbert space of the
  resulting representation; the subquotient lies in `w`;
* the vanishing statement at `u, v, 0`, with the one-point type `Unit` as the
  argument type of the expansion;
* the asymptotics statement at `u, v`, its only universe parameters.

Sources. The conclusion is Wallach's Theorem 3.8.3 (Nolan R. Wallach,
*Real Reductive Groups I*, Academic Press, 1988, pp. 98–100), together with the
finite-dimensionality that Corollary 3.7.2 (Osborne) gives. The route that the
hypotheses describe is that of W. Casselman and D. Miličić, *Asymptotic
behavior of matrix coefficients of admissible representations*, Duke Math. J.
49 (1982), §8, in particular 8.16–8.21, pp. 912–914: an irreducible module with
`𝔫_ℂ X = X` would be the Harish-Chandra module of a Hilbert representation
whose matrix coefficients have expansions with exponents decreasing without
bound, contradicting the growth bound of the representation. The design note
explains, under S5.3a, why this route is used instead of Wallach's.

In outline:

1. By Osborne's statement, `X` is finitely generated over `U(𝔫_ℂ)`, and the
   images of finitely many generators span `X ⧸ 𝔫_ℂ X`.
2. Suppose `𝔫_ℂ X = X`. Since `U(𝔤_ℂ)` is Noetherian, `X` has an irreducible
   quotient `Q`, and `𝔫_ℂ Q = Q`.
3. The algebraic subquotient theorem presents `Q` as a subquotient of the
   Harish-Chandra module of a minimal principal series, which is admissible and
   on which `K` acts unitarily; the globalization statement then makes `Q` the
   Harish-Chandra module of an admissible Hilbert representation `π` on which
   `K` acts unitarily.
4. For the opposite pair, `𝔫_ℂ` is spanned by negative root spaces. Iterating
   `𝔫_ℂ Q = Q` writes a matrix coefficient of `π` on the positive chamber as a
   combination of matrix coefficients multiplied by exponentials whose
   exponents grow without bound in the negative direction.
5. The asymptotics statement expands these coefficients; the vanishing
   statement compares the expansions, so a nonzero leading exponent of a
   nonzero coefficient lies arbitrarily far below a bound that the norm of `π`
   on the split component imposes. This contradiction gives `𝔫_ℂ X ≠ X`.
