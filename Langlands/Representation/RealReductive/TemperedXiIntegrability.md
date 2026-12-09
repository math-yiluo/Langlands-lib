# Spherical \(L^p\) integrability and dominated coefficients

`SphericalXiLpStatement` states that for a linear real reductive group of inner
type and any of its Iwasawa coordinates the restriction of \(\Xi\) to the zero
group \({}^0G\) belongs to \(L^p({}^0G,\mu)\) for every finite real \(p>2\)
and every Haar measure \(\mu\) on the Borel σ-algebra. The analytic input
is Knapp, *Representation Theory of Semisimple Groups* (1986), (7.48), printed
p. 188, given there on the group in the semisimple setting. The zero group
in the statement removes the split central directions.

`IsTemperedXi.hasLpCoefficients` takes membership of the restriction of `sphericalXi` to the
zero group in `Lᵖ(μ)` as a hypothesis. The coefficient is continuous by
`continuous_coefficient`, and the bound in `IsTemperedXi` has a nonnegative constant.
Positivity of `sphericalXi` identifies its norm with its value, so `MemLp.of_le_mul` gives
`Lᵖ(μ)` membership for the coefficient.

`IsTemperedXi.isTempered_of_memLp` applies this result for each real `p > 2` and retains
unitarity on the zero group. These lemmas implement the domination argument of Knapp,
*Representation Theory of Semisimple Groups* (1986), Theorem 8.53, (d) ⇒ (a), printed pp.
260–261, which uses (7.48), printed p. 188. They apply to arbitrary Hilbert representations
and Borel measures when the indicated integrability of the spherical function holds.
`IsTemperedXi.isTempered_of_sphericalXiLp` specializes the domination argument to
the hypothesis `SphericalXiLpStatement`.
