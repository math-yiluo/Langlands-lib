# Tame symbols in the original residue fields of a function field

Let `F` be a field with a `k`-algebra structure and let
`v : AlgebraicCurve.Place k F` be a place: a valuation subring
`v.toValuationSubring` of `F` that contains the image of `k`, is different from
`F` and is a principal ideal ring, hence a discrete valuation ring.
Write `ord_v` for `v.ord` and `κ(v)` for `v.ResidueField`, the residue field of
`v.toValuationSubring`.

## The construction

`Langlands.KTheory.tameSymbol` (module `Langlands.KTheory.TameSymbol`) is the tame
symbol of a valuation `Valuation F ℤᵐ⁰`, with values in the units of the residue
field of that valuation's own valuation subring. Here it is applied to the
normalized adic valuation `v.adicValuation`, for which a uniformizer has valuation
`WithZero.exp (-1)`. Its valuation subring is a different term from
`v.toValuationSubring`, but the theorem `AlgebraicCurve.Place.adicValuation_valuationSubring`
shows that the two are the same subring of `F`.

- `curvePlaceAdicIntegerEquiv v` is the ring equivalence
  `v.adicValuation.valuationSubring ≃+* v.toValuationSubring` given by this equality
  (`RingEquiv.subringCongr`); `coe_curvePlaceAdicIntegerEquiv` records that it does
  not move elements of `F`.
- `curvePlaceTameSymbol v a b : κ(v)ˣ`, for `a b : Fˣ`, is
  `tameSymbol v.adicValuation a b` pushed forward along the residue-field
  equivalence `IsLocalRing.ResidueField.mapEquiv` of `curvePlaceAdicIntegerEquiv v`.

`valuationOrder_adicValuation` records that the order `valuationOrder` used by
`tameSymbol` is, for `v.adicValuation`, definitionally `ord_v`.

## The reduction formula

Put \(r=\operatorname{ord}_v(a)\) and \(s=\operatorname{ord}_v(b)\).

- `signedQuotient_mem_curvePlace` states that Milnor's signed quotient
  \((-1)^{rs}a^{s}b^{-r}\) lies in `v.toValuationSubring`. The proof takes the
  valuation-ring unit `tameSymbolUnit v.adicValuation a b`, whose image in `F` is
  this quotient (`val_tameSymbolUnit`), and moves it along
  `curvePlaceAdicIntegerEquiv v`.
- `curvePlaceTameSymbol_eq_residue` states that for every
  `x : v.toValuationSubring` whose image in `F` is
  \((-1)^{rs}a^{s}b^{-r}\), the symbol, as an element of `κ(v)`, is
  `IsLocalRing.residue v.toValuationSubring x`. The proof unfolds the residue
  equivalence and `ValuationSubring.unitGroupToResidueFieldUnits` and compares the
  two elements of the valuation ring by their images in `F`.
- `coe_curvePlaceTameSymbol` is the case where `x` is the signed quotient itself,
  with the membership proof `signedQuotient_mem_curvePlace`.

Thus
\[
  \partial_v(a,b) \;=\; \overline{(-1)^{\operatorname{ord}_v(a)\operatorname{ord}_v(b)}
  \,a^{\operatorname{ord}_v(b)}\,b^{-\operatorname{ord}_v(a)}}\in\kappa(v)^\times ,
\]
the reduction being taken in the original valuation ring. This is Milnor's
orientation. `curvePlaceTameSymbol_unit_uniformizer` states it on generators: if
`u` is a unit of `v.toValuationSubring`, `a : Fˣ` has image `u` in `F` and `π : Fˣ`
has `ord_v(π) = 1`, then the symbol of \((a,\pi)\) is the residue
\(\overline u\) of `u` in `κ(v)`. Its proof applies
`curvePlaceTameSymbol_eq_residue` with \(r=0\) (`AlgebraicCurve.Place.ord_coe_unit`)
and \(s=1\), where the signed quotient is `a` itself.

## Integral units and finite support

`curvePlaceTameSymbol_eq_one_of_integral` states that if `a`, `a⁻¹`, `b` and `b⁻¹`
all lie in `v.toValuationSubring`, then `curvePlaceTameSymbol v a b = 1`. By
`AlgebraicCurve.Place.mem_iff_adicValuation_le_one`, `a` and its inverse have
adic valuation at most one, so `v.adicValuation a = 1` and `a` lies in the unit
group of `v.adicValuation.valuationSubring`; likewise for `b`. The two-unit
formula `tameSymbol_unitGroup_unitGroup` then gives the value one, and the
residue equivalence preserves it.

`curvePlaceTameSymbol_support_subset` states that the places `v` with
`curvePlaceTameSymbol v a b ≠ 1` lie in the union of the four pole sets
\(\{v : x\notin\mathcal O_v\}\) for \(x=a,a^{-1},b,b^{-1}\); it is the
contrapositive of the previous statement and holds for any `k`-algebra `F`.

`curvePlaceTameSymbol_support_finite` assumes that `k` is perfect and that `F` is
a function field over `k` (`FunctionField k F`, with compatible `RatFunc k`- and
`k`-algebra structures). Under these hypotheses
`Langlands.Global.curvePlaceFinitePoles` shows that each of the four pole sets is
finite, so for fixed `a` and `b` the set of places with
`curvePlaceTameSymbol v a b ≠ 1` is finite.

## Sources

- John Milnor, *Introduction to Algebraic K-Theory* (1971), Lemma 11.5,
  printed p. 98, PDF p. 102: for a discrete valuation with residue field
  \(\bar F\), the tame symbol is
  \(d_v(x,y)=(-1)^{v(x)v(y)}x^{v(y)}/y^{v(x)} \bmod \mathfrak p\) in \(\bar F^\times\).
  Registered as `milnor-1971-introduction-algebraic-k-theory` with SHA-256
  `cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
- Hyman Bass and John Tate, *The Milnor ring of a global field*, Algebraic
  K-Theory II, Lecture Notes in Mathematics 342 (1973), Proposition 4.5(e),
  printed pp. 370–372 (typescript pp. 22–24, PDF pp. 24–26): the valuation
  boundary \(\partial_v : K_2F\to K_1k(v)\) sends \(\{a,b\}\) to the residue of
  \((-1)^{v(a)v(b)}a^{v(b)}/b^{v(a)}\). Registered as
  `bass-tate-1973-milnor-ring-global-field` with SHA-256
  `e1ac8c15b1d5c1ef9d1512e7aec48720aa1ce97880e5b55e002d9617b361654f`.

The sources state the formula for an abstract discrete valuation; the
identification of the residue field of the normalized adic valuation with the
residue field of the original valuation ring, and the finiteness of the support,
are derived here from the Library results named above.
