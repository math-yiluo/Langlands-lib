# The local datum for Kottwitz's test functions

`Langlands.Shimura.KottwitzLocal.TestDatum` fixes the groups, hyperspecial
levels, Frobenius, and double coset for the local calculation in Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §5, pp. 662–663. The base group is the group of
similitude points over the completion `BaseField p`, canonically identified
with `ℚ_[p]` by `baseFieldEquiv`. The points over the extension use the same
rational algebra with involution.

## Unramified extension and the two levels

`GeometricChart` extends the given unramified matrix chart to the chosen
algebraic closure of `ℚ_p`. Its labels are CM embeddings `i`, and the embedding
of the corresponding completion restricts on the CM field to `θ ∘ i`. Its
integrality condition identifies the integers of each completion inside the
valuation ring of the algebraic closure. The geometric matrix order over a
field in the closure consists of elements with integral entries in all chart
matrices. `integralLevel` takes similitudes whose underlying matrix entries and
those of their inverses belong to this order. This describes the integral model
by descent of the matrix order over the unramified splitting field. In
particular `integralLevel_base` identifies the subgroup at the base field with
the published chart level. The same condition on the extension points allows
nonsplit quadratic factors over either field. The compactness and openness of
the two levels are explicit inputs to `TestDatum`.

`FrobeniusExtension` is an unramified field extension of the specified degree in
the closure, with an arithmetic Frobenius that restricts from inverse geometric
Frobenius. The degree in `TestDatum` is `localDegree p θ nfun * j`, where
`localDegree` is the length of the Frobenius orbit of the Hodge multiplicities.
For positive `j` this is the unramified extension containing the reflex
completion with relative degree `j`. `TestDatum.twist` acts by arithmetic
Frobenius on the coefficients of the similitude points, and `TestDatum.norm`
is the ordered product of its iterates on an extension point.

## The characteristic function

`TestDatum.phi` is the rational spherical Hecke element of the double coset
of `TestDatum.representative` at the extension level. The representative
specification evaluates the cocharacter at the uniformizer `p`. In the ordinary
group the multiplier is `p` and the matrix at `i` is diagonal with `p` in the
first `nfun i` positions and `1` elsewhere. These exponents use the inverse map
from the opposite frame group, with signs as in the correction following
(19.6) of Kottwitz, *Points on some Shimura varieties over finite fields*,
J. Amer. Math. Soc. 5 (1992), p. 442. The double-coset convention is the
one in Kottwitz, *Shimura varieties and twisted orbital integrals*, Math. Ann.
269 (1984), §2.1, pp. 293–294.
