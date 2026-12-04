# Localization and flatness of the Harris coefficient fields

Let `p` be the rational finite place, `ℓ` its coefficient prime, and
`l` a place of `K` above `p`. The element `ℓ` is nonzero and has valuation
less than one in the completion at `l`. Given a nonzero element of the
completed field, multiplying by successive powers of `ℓ` converges to zero.
The valuation subring is open, so a sufficiently high power puts the
element in the local integers. This proves that the completed field is
the localization of `CoefficientIntegers l` obtained by inverting `ℓ`.
The product localization theorem applies because the set of coefficient
places above `p` is finite. Thus `HarrisCoefficientFields K p` is the
localization of `HarrisCoefficientIntegers K p` away from `ℓ`.

The product-ring element supported at `l` with value `ℓ` both selects
the component and inverts the coefficient prime there. Multiplying
two elements with equal `l`-coordinates by this element makes them
equal. The denominators from the valuation-ring localization give the
other localization conditions. This proves that the algebra map
`harrisCoefficientComponentAlgebra` used in λ-adic cohomology is a
localization and gives `harrisCoefficientComponent_flat`.
