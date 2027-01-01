# Removing a unipotent factor from a split bound

`InApartment.splitBound_remove_unipotent` considers a cocharacter $\nu$, a
point $h$ carrying it into the chart apartment, a point $g$ of its
unipotent radical and a rational Lie vector $X$ homogeneous for $\nu$.
If $\operatorname{Ad}(hg)X$ satisfies the chart bound at a given position
and rational depth, then $\operatorname{Ad}(h)X$ satisfies the same bound.

First suppose the cocharacter already lies in the chart apartment, with
weight function $w$. On rational vectors extended to the separable closure,
the weight-$n$ projection retains precisely the root coordinates for which
$w(\alpha)=n$ and retains the toral part only at $n=0$.
`InApartment.part_coordinates` proves this by induction over the sum of
the rational weight spaces. On a single weight space it uses
`InApartment.weight_support` and `weightPart_lieKernelMapLinear`. The
coordinate description then gives `InApartment.splitBound_part`, since
setting a coordinate to zero preserves its bound.

Write $P_n$ for this projection. The diagonal block identity
$P_n\operatorname{Ad}(g)P_n=P_n$ for the unipotent radical shows that
projecting the translate of a weight-$n$ vector recovers that vector.
Naturality of the adjoint action identifies this geometric calculation with
the extension of the rational action. Applying the bound-preserving
projection removes $g$.

Finally conjugation by $h$ transports the weight space and sends $g$ to
$hgh^{-1}$ in the unipotent radical for the transported cocharacter.
The preceding calculation applied to $\operatorname{Ad}(h)X$ yields the
claimed implication.
