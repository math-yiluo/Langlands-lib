# Commutativity of the unit group scheme of a commutative finite free algebra

The module `Langlands.GroupScheme.FiniteFreeAlgebraUnitsCommutative` uses the
namespace `Langlands.GroupScheme.FiniteFreeAlgebraUnits`. Let \(R\) be a
commutative ring and \(A\) an \(R\)-algebra with a finite basis `b`. Then
`groupScheme b` (module `Langlands.GroupScheme.FiniteFreeAlgebraUnits`) is the
group scheme of units of \(A\) over \(\operatorname{Spec}R\), representing
\(T\mapsto(\Gamma(T)\otimes_RA)^\times\). For commutative \(A\) this is the
Weil restriction \(R_{A/R}\mathbb G_m\).

When \(A\) is commutative, every group of points
\((\Gamma(T)\otimes_RA)^\times\) is commutative, so the group scheme is
commutative. In the linear case of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §§3.6.1–2 (printed p. 46),
the unit groups of the spectral order \(B\) and its normalization \(B^\flat\)
enter the description of the geometric points of the local Picard group.
Both algebras are commutative. The instances below supply commutativity and
smoothness for their unit group schemes, two hypotheses of
`Langlands.GroupScheme.Loop.PicardKernelStatement`.

## Contents

- `groupScheme_isCommMonObj` provides `IsCommMonObj (groupScheme b).X` for
  commutative \(A\).
- `groupScheme_isCommMonObj_of` gives the same instance over a base written
  `CommRingCat.of R`.
- `groupScheme_smooth_of` specializes `groupScheme_smooth` to give
  `Smooth (groupScheme b).X.hom` over a base written `CommRingCat.of R`.

The `_of` instances expose the base `CommRingCat.of R` to instance search,
as needed for `CommRingCat.of (PowerSeries k)` and the spectral algebras of
`Langlands.Ngo.LinearSpringer.SpectralOrder`. They follow the same pattern as
`groupScheme_isAffineHom_of` in `Langlands.GroupScheme.Lie.FiniteFreeAlgebraUnitsLie`
for affineness.

## Proof

Commutativity of a group object is checked on points with
`isCommMonObj_iff_isMulCommutative`. On \(T\)-points, the multiplicative
equivalence `pointsEquiv b T` with \((\Gamma(T)\otimes_RA)^\times\) is
injective and carries products to products, and \((\Gamma(T)\otimes_RA)^\times\)
is commutative because \(\Gamma(T)\otimes_RA\) is a commutative ring. The `_of`
instances are the general instances applied to `b`.
