# Torus shifts specified by valuations

The shifts in `FacetOriginModel` prescribe a particular power of the
uniformizer on each root. Transporting the split bounds only uses the
valuations of these powers. `Chart.ValuationShift v h` retains exactly the
equations
\[
  \nu(\alpha(h)) = v(\alpha)
\]
for the roots in the chart, with $\nu$ the normalized additive valuation
extended to the separable closure. This condition makes sense at every
rational position.

## Existence

`OriginCoords.exists_value` uses the framed power of valuation $-1$.
Write $a$ for this element. For any positive integer $n$, one can find
$x$ with $\nu(x^n)=\nu(a)$. When $n$ is nonzero in the field, take an
$n$-th root in the separable closure. When $n$ is zero in the field, solve
the separable equation $x^n+x=a$. Then $x$ must have negative valuation,
so $n\nu(x)<\nu(x)$ and the first summand gives the valuation of the sum.
Taking $n$ to be the denominator of $d$ and raising $x$ to the negative
of its numerator gives an element of valuation $d$.

`Chart.exists_valuationShift` assigns such elements to a basis of the
character lattice, with valuations given by $v$. The assignment extends
multiplicatively to all characters. Induction on the span of the basis
checks the valuation identity. The split torus realizes this homomorphism
by `exists_characterValue_eq`.

## The full fixer

`Chart.ValuationShift.splitBound_iff` transports split bounds to the
origin by conjugation. The toral component is unchanged, and the extra
valuation on a root line changes the bound $d-v(\alpha)$ to $d$.
`fixer_le_integral` then applies the integral point criterion of an origin
model. The split lattice is preserved by the conjugate of a full fixer
element. Character values are unchanged by conjugation and are integral
by `Chart.fixer_character_integral`. This adapts the proof of
`originFixerIntegral` in `FacetOriginFixerIntegral`. The valuation
condition does not specify the leading units of the root multipliers.
