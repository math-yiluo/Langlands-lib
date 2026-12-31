# Normalized local Langlands laws for tori

Import `Langlands.Endoscopy.TorusLLC.Laws` and open
`Langlands.Endoscopy.TorusLLC`. For the three Weil projections of
`Langlands.Endoscopy.MW.Triplet`, the following choices supply the
correspondence on all tori and the associated `MW.TorusLaw`.

| Base and convention | Normalized family | Torus law |
| --- | --- | --- |
| Nonarchimedean $F$, geometric | `geometricFamily F` | `geometricTorusLaw F` |
| Nonarchimedean $F$, arithmetic | `arithmeticFamily F` | `arithmeticTorusLaw F` |
| Real | `realFamily` | `realTorusLaw` |
| Real, inverse | `realFamily.opposite` | `oppositeRealTorusLaw` |
| Complex | `complexFamily` | `complexTorusLaw` |
| Complex, inverse | `complexFamily.opposite` | `oppositeComplexTorusLaw` |

The nonarchimedean base has characteristic zero. Applying `nonarchTorusLLC`
to `geometricReciprocity_spec F` gives a unique normalized correspondence.
`geometricFamily F` packages it with the abelianization property of
`geometricReciprocity F` from `NonarchArtin`.
The geometric Artin map sends uniformizers to geometric
Frobenius on unramified extensions. `arithmeticFamily F` inverts both
reciprocity and characters. `arithmeticReciprocity_spec` identifies its
normalization by the arithmetic Artin symbols. The comparison with
cocharacter coordinates is `geometricTorusLaw_assign`, and
`arithmeticTorusLaw_assign` gives the pointwise inverse.

In the real case the base-field reciprocity map sends $zj^b$ to
$(-1)^b |z|^2$ and the complex extension uses the identity on
$\mathbb C^\times$. For the complex base the map is also the identity.
`Real` and `Complex` provide these families and the analogous assignment
formulas. See `Reciprocity` for the conventions of Tate, *Number theoretic
background*, §§1.4.1 and 1.4.3.

## Using a family

For a row with family $D$, `D.correspondence T hT` is the homomorphism
from continuous cocycles to continuous characters of $T(F)$.
`D.ordinary T hT` gives `Cover.IsOrdinaryTorusLLC`, including surjectivity,
equality of characters exactly modulo coboundaries, and the equivalence of
boundedness with unitarity. `D.natural` applies to every morphism of tori.
`D.unique` determines the entire family from the normalization.

In fundamental group coordinates use `D.law`. For a central parameter $a$
and rational point $x$, `D.law_assign` is

$$D.\mathrm{law}(a)(x)=D_T(\mathrm{cocharacterCocycle}(a))
  (\mathrm{rationalPointsMulEquiv}(x)).$$

`D.law_assign_symm` gives the reverse comparison.
`D.law_surjective`, `D.law_assign_eq_iff`, `D.law_unitary_iff` and
`D.law.natural` express the corresponding properties in these coordinates.

For a finite subextension $E$ in the algebraic closure,
`D.induced` and `D.law_induced` evaluate at $r_E(w)$ by restricting the
cocycle to $W_E$ and evaluating at the identity embedding. For a finite
extension given by an abstract field and an embedding into the closure,
use `D.induced_extension` and `D.law_induced_extension`.
