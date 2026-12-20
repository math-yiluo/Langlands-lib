# Detecting arithmetic vanishing by Weil realization

`arithmeticExtVanishing` proves `ArithmeticExtVanishingStatement`.
It applies the two-degree weight argument of Beilinson, Bernstein and
Deligne, *Faisceaux pervers*, Astérisque 100 (1982), Proposition 5.1.15,
p. 129, via the arithmetic realization functor.

Realize a morphism $K\to M[i]$ and compose with the isomorphism that
identifies the realization of the shift with the shift of the realization.
The two arithmetic bounds are precisely the bounds required in
`weilExtVanishing`, so the resulting Weil map vanishes. The same holds
for the realization of the zero map. Cancel the shift comparison and use
the faithfulness in `weilRealizationFullyFaithful` to deduce equality
of the original arithmetic maps.

At $i=1$, purity of $A$ of weight $v$ supplies the upper bound on the
source and purity of $B$ of weight $w$ supplies the lower bound on the
target. The required inequality is $v+1<w+1$, which follows from $v<w$.
This proves `PureExtVanishing` in every perverse degree. The degree
conditions play no role in this last specialization.
