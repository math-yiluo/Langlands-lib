# Weyl-invariant symbols in Cartan slice coordinates

The complex Weyl group acts on the Cartan dual. The map
`cartanSliceWeylAction` transports this action to the slice dual and
pulls back polynomials along the inverse action. Thus evaluating a
transformed polynomial at \(\nu\) evaluates the original polynomial at
\(w^{-1}\nu\). On linear generators these evaluations yield the real
directional restrictions `cartanSliceWeylRate`. If the orbit map of \(\nu\)
is injective, these restrictions are distinct because the real slice
directions span its complexification.

The Cartan radial symbol uses the shifted Harish-Chandra projection with
the enveloping antipode and the negative linear map on generators. For
the half-sum of positive roots, `exists_cartanRadialSymbol_of_weylInvariant`
proves that every invariant polynomial in slice coordinates is such a
symbol. Transport by the negative coordinate map makes it a Weyl-invariant
polynomial on the Cartan dual. Surjectivity of `harishChandraMap` lifts it
to the center, and applying the antipode supplies a central element whose
radial symbol is the original polynomial. This uses the Harish-Chandra
isomorphism with the shift of Knapp, *Representation Theory of Semisimple
Groups* (1986), §VIII.5, Theorem 8.18 and (8.33).
