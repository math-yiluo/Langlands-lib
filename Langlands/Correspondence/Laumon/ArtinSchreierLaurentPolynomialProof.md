# Artin–Schreier quotients of `R[T]` and `R((T⁻¹))`: proof

`Langlands.Henniart.Laumon.artinSchreierLaurentPolynomial` proves
`ArtinSchreierLaurentPolynomialStatement`. For every prime `p` and every commutative ring `R`
with `(p : R) = 0`, the map `artinSchreierQuotientMap p (artinSchreierLaurentHom R) _` from the
Artin–Schreier quotient of `R[T]` to that of `LaurentSeries R` is bijective.
[Statement and definitions](ArtinSchreierComparison.md)

Here `LaurentSeries R` is `R((u))` with `u = T⁻¹`, and `artinSchreierLaurentHom R` sends `T` to
`u⁻¹ = single (-1) 1`. The Artin–Schreier map is weil-conjectures's
`artinSchreierAddHom p h : x ↦ x ^ p − x`. Write `℘` for it below.

## Auxiliary results of the module

All are in the namespace `Langlands.Henniart.Laumon`.

- `artinSchreierLaurentHom_monomial`: `artinSchreierLaurentHom R (monomial k r) = single (-k) r`.
- `artinSchreierLaurentHom_coeff`: the coefficient of `u ^ n` in the image of `a ∈ R[T]` is
  `a.coeff (-n).toNat` for `n ≤ 0` and `0` for `n > 0`. The proof is by induction on `a`
  (`Polynomial.induction_on'`), with the monomial case read off from
  `artinSchreierLaurentHom_monomial`.
- `exists_eq_artinSchreierLaurentHom_add_ofPowerSeries`: every `x ∈ LaurentSeries R` is
  `artinSchreierLaurentHom R a + ofPowerSeries g` for a polynomial `a` and a power series `g`
  with `constantCoeff g = 0`. This is Katz's decomposition `R((T⁻¹)) = R[T] ⊕ T⁻¹R[[T⁻¹]]`. The
  proof takes `a = Σ_{k ≤ (−order x).toNat} monomial k (x.coeff (−k))` and `g` with coefficients
  `x.coeff n` for `n ≥ 1` and `0` for `n = 0`. It compares coefficients with
  `artinSchreierLaurentHom_coeff` and `PowerSeries.coeff_coe`. Below the order, the
  coefficients of `x` vanish by `HahnSeries.coeff_eq_zero_of_lt_order`.
- `artinSchreierQuotientMap_mk`: the induced map of quotients sends the class of `b` to the
  class of `φ b` (true by definition).
- `map_artinSchreierAddHom`: a ring map `φ` satisfies `φ (℘ b) = ℘ (φ b)`.

## The proof of the theorem

The hypotheses `(p : R[T]) = 0`, `(p : LaurentSeries R) = 0` and `(p : R⟦X⟧) = 0` come from
`natCast_eq_zero_of_ringHom` along `Polynomial.C`, `artinSchreierLaurentHom R` and
`PowerSeries.C`. Write `ι = artinSchreierLaurentHom R` and `j = HahnSeries.ofPowerSeries ℤ R`.
Both are ring maps, so both commute with `℘` (`map_artinSchreierAddHom`).

**Injectivity.** Take polynomials `a₁`, `a₂` whose classes have the same image. Then
`−ι a₁ + ι a₂ = ℘ z` for some Laurent series `z` (`QuotientAddGroup.eq`). Decompose
`z = ι c + j g` with `constantCoeff g = 0`. The claim is `−a₁ + a₂ = ℘ c`. Put
`d = −a₁ + a₂ − ℘ c`. Since `℘` is additive and commutes with `ι` and `j`,
`ι d = ℘ (ι c + j g) − ℘ (ι c) = ℘ (j g) = j (℘ g)`. For each `k`, compare the coefficients of
`u ^ (−k)`. On the left it is `d.coeff k` (`artinSchreierLaurentHom_coeff`). On the right it is
`0` for `k > 0`, because `j` creates no negative powers of `u`. For `k = 0` it is the constant
term of `g ^ p − g`, which is `0 ^ p − 0 = 0`. Hence `d = 0`, that is `−a₁ + a₂ = ℘ c`, and the
classes of `a₁` and `a₂` agree.

**Surjectivity.** Take the class of a Laurent series `z` and decompose `z = ι c + j g` with
`constantCoeff g = 0`. By `Langlands.ArtinSchreier.exists_pow_sub_eq` there is a power series
`f` with `f ^ p − f = g`. Then `℘ (j f) = j (℘ f) = j g`, so `−ι c + z = j g` lies in the
image of `℘`. The class of `c` therefore maps to the class of `z`.
[The Artin–Schreier equation in power series](../../RingTheory/PowerSeriesArtinSchreier.md)

## Relation to the source

The route is Katz's. The decomposition `R((T⁻¹)) = R[T] ⊕ T⁻¹R[[T⁻¹]]` is stable under `℘`, and
`℘` is bijective on the second summand. Katz derives that bijectivity from the topological
nilpotence of `F`. The module `Langlands.RingTheory.PowerSeriesArtinSchreier` proves it by a
coefficient recursion. The proof here uses that bijectivity only for surjectivity. Injectivity
needs only that `℘` maps each summand into itself.

- Katz, *Local-to-global extensions of representations of fundamental groups*,
  `katz-1986-local-to-global-extensions`, SHA-256
  `de5a870ed52f6b0c66235cb4a5e6a3c4158b89ea8bd7f77f977b63d95694057b`,
  (1.4.5), p. 80. [Published article](https://www.numdam.org/item/10.5802/aif.1069.pdf)

## Dependencies

The module imports `Langlands.Correspondence.Laumon.ArtinSchreierComparison` and
`Langlands.RingTheory.PowerSeriesArtinSchreier`. The final theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`.
