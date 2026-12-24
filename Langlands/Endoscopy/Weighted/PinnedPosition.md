# The hyperspecial position in a finite pinned chart

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
p. 153, (1), uses the decomposition $g=k u m$ and the implication
$u m\in K\Rightarrow m\in K$. The same twisted space must carry the
Jordan decomposition and logarithm of §§4.2 and 4.4, pp. 141–142 and
144–145. `TwistChart.exists_pinned_origin` constructs one realization
with both `AmbientUnitPosition` and `HasExponentialDecomposition`.

The inputs are a `TwistedLeviModel`, a change of coordinates `TwistChart`
identifying the origin, the compact subgroup and the image of the Levi
with those of the regular datum, and `ChartOrderBound T n`. In addition
to the field and group bounds in the model, the order of the pinned
automorphism and a positive exponent $n$ killing the Galois differences
of the correction point must be prime to the residue characteristic.

`TwistedLeviModel.unit_radical` takes a fixed cocharacter with centralizer
equal to the Levi. It lifts the cocharacter to that Levi, so
`leviCocharacterIwasawa` gives the integral projection and the decomposition
with the compact factor on the right. Apply the decomposition to $g^{-1}$
and conjugate the inverse unipotent factor by the inverse Levi factor to
get the required order. The centralizer normalizes the dynamic unipotent
subgroup, and functoriality under the twist preserves it because the
cocharacter is fixed.

`pinnedOrigin` transports the finite chart of `pinnedDecomposition` by the
inverse coordinate isomorphisms. In `pinned_position` the torsion part of
the unit origin belongs to the unit coset. Its prime-to-residue-characteristic
power is the identity, which lies in the image of the compact subgroup.
Transport of the radical and Levi gives the remaining position conditions.
Composition with the original coordinates recovers both finite chart maps,
so `pinnedLogarithm` applies. Finally `finitePinnedChart` supplies a field
of definition for the correction.
