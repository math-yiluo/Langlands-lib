# Opposite induction in classical Levi coordinates

The comparison in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, Appendix B, Theorem B.2.3(5) and §B.3,
uses the same Levi for both inductions. Here the ambient group has a fixed
rational chart `D`. The input `R : L.RationalData D` puts a classical
parabolic and its Levi in standard position by changing this chart by an
inner automorphism. The coefficients live on the product
\(\mathrm{GL}_k(E)\times H\) specified by `L.equiv`.

`RationalRealization.withOpposite` works for any semidirect decomposition
identified with a standard one in the chart. It chooses a standard
cocharacter for the root subset and uses the inverse cocharacter to define
the opposite parabolic and radical. Pulling back the opposite decomposition
and closedness of the radical along the inverse chart gives the required
concrete data. The Levi is literally the given subgroup by its membership
criterion. `R.oppositeData` uses this construction with the chart conjugated
by `R.x`, so the first induction uses `L.decomp` and `L.closed`.

`aubertActionConjugateIso` restricts the natural change of chart for the
ambient Aubert functor to finite-length representations. Composing its
inverse with `realizedOppositeInductionIso` gives
`conjugateRealizedOppositeIso` for any chosen topological group model of
the Levi. The Levi chart can itself be changed by an inner automorphism
using the same `aubertActionConjugateIso`.

Assuming `RationalAubertOppositeInductionStatement`, the specialization
`R.productOppositeInductionIso` identifies \(D_G i_P\) with
\(i_{\overline P}D_{\mathrm{GL}_k(E)\times H}\) on the full finite-length
category of the product. Both normalized inductions first pull back by
`L.equiv`. The Levi duality is the action of the induced chart
`R.productLevi` on the product as a whole. Naturality applies to all
coefficient morphisms, and `dualMap_inducedDualTargetIso` expresses it
through chosen models of the induced representations.
