# Choosing an admissible source for a change of chart

`LeadingMotion.admissible_source` starts from an admissible position
\(w\) of the changed chart. It gives an admissible position of the
original chart and a rational element carrying that position to \(w\)
across the change. The prime bound, normalization and maximal apartment
hypotheses enter through the split bound comparison and the choice of a
tame representative.

First take \(z,p\) from `rechart_bounds`. The bounds determine the root
coordinates of \(z\) but leave room to adjust its character values. For
each rational character \(\chi\), the required displacement is
\[
  H(\chi)=\operatorname{ord}(\chi(g))+
           \operatorname{valuationHeight}(p)(\chi).
\]
Here \(g\) is the geometric change of chart. Its character values are
fixed over the tame field, so `PositionDescent.val_tame` gives rational
valuations with prime-to-residue-characteristic denominators. The
valuation height of the rational element is integral. Multiplicativity
of character evaluation gives an additive \(H\) with the same denominator
property.

Apply `restrictedHeightStatement` to the difference between the current
displacement \(w-z\) on restricted characters and \(H\). This gives
a correction \(c\) vanishing on the roots. Adding \(c\) to the source
preserves all bounds and gives the prescribed displacement. The
corrected character values are tame since they are the values of \(w\)
minus \(H\). Each root value is also tame. It is the depth threshold at
\(w\) of the rational adjoint translate of the corresponding original
root vector. This translate is fixed over the tame field, so
`PositionDescent.tame_of_fixed_bound` applies.

`facetTameRepresentative` gives a tame source agreeing with \(z+c\)
on roots and restricted characters. The rational adjoint action commutes
with Galois, so stability of the changed bounds gives stability of the
source bounds. `Chart.Realizes.position_iff` converts this back to the
position equations. The depth is unchanged.

`LeadingMotion.ambient_source` then applies `liftPosition` using an
admissible ambient reference point. The lift preserves subsystem root
values and all transport-fixed weights, including the restrictions of
the subsystem's rational characters. Thus the same rational element
still satisfies both clauses of `Chart.CarriesTo`.
