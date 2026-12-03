# The scalar of the weighted c-family on a common regular region

The inputs include the ambient and lower density packages with nonzero
canonical scalars and the common compact normalization
`CommonCompactNormalization`. The latter supplies the lower compact
inclusion for induction in stages. The proof uses a
`CompactContinuationSystem` on the common Levi with the Iwasawa
decompositions at its vertices, a nontrivial irreducible admissible
inducing representation, and a split component of the represented
parameter Levi. At each of `x` and `y` a supplied nonzero regular
function gives irreducibility of the corresponding induction on its
nonvanishing locus.

`exists_weightedCScalar_roundTrip` constructs regular functions `a` and
`d ≠ 0` on the translated parameter scheme, an open set `S` dense in the
unramified characters and on their unitary subgroup, and a constant `κ`. At
every point of `S`:

- all ordered pairs of the five vertices `θ`, `θ.opposite`, `x`,
  `x.opposite`, `y` are regular;
- `d` does not vanish and the inductions at `x` and `y` are irreducible;
- the outer round trip `J(x, y) J(y, x)` is a scalar `j` with
  `(a/d) · j = κ`.

Moreover, at every point of the weighted domain whose lifted parameter lies
in `S`, the actual density ratio `µ^G · (µ^{M'})⁻¹` equals `a/d`.

The proof takes the fraction data from `exists_weightedC_ambientRoundTrip`
and `exists_weightedC_lowerRoundTrip` and the scalar product identity from
`exists_gallery_roundTrip_product`. At a regular parameter,
`weightedC_roundTrip_point` applies `gallery_roundTrip_point_product`,
substitutes the lower scalar in the product identity, and uses
`weight_mul_roundTrip_of_scalar_product` to cancel the density factors.

The fraction assembly works in a subalgebra of complex-valued functions.
It chooses a region using `weightedC_commonRegion` for the product of the
package denominators, the required numerators and the irreducibility cuts.
It splits their pointwise nonvanishing, evaluates the fraction and uses the
package density formulas at each lifted parameter. The specialization uses
the given regularity, irreducibility and outer-scalar predicates.

The constant is
`κ = (dG/dM) · s·t₀/t₁`. Here `dG` and `dM` are the density constants, `s` is
the gallery factor, and `t₀`, `t₁` are the positive Haar factors of the two
package comparisons.

This is the scalar identity in the proof of Lemma V.2.2 of Waldspurger,
printed pp. 293–294, where `xy = ∏ j_α(sω)` is computed by IV.3(2) and (4) and
cancelled against `µ^G(ω) µ^{M'}(sω)⁻¹`. The Lean statement keeps the positive
Haar factors in `κ` and needs only that the product is constant (source `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`).
