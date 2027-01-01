# Moving a split bound back to a realized chart

`LeadingMotion.rechart_bounds` treats a change of chart within a single
group. The original chart is normalized, realizes its transport and has a
maximal split apartment. The changed chart realizes a transport with a
given rational position. Under the prime and rank bounds there are a
rational group element and a rational position in the original chart
whose split bounds agree at every depth with those of the changed chart
after applying the rational adjoint action.

The two realizations give Kummer fields of definition. `common_field`
takes the product of their tame indices. The resulting Kummer field
contains both fields and its ramification index divides the product.
Thus the two charts can use the same tame building embedding.

In `toral_move`, the full split lattice formula realizes the changed
position at a Galois-fixed building point over this field. Write its
preimage under tame descent as a rational translate by \(a\) of a
distinguished apartment point. `facetTameToralLattice` for the original
chart supplies a rational element \(m\) whose inverse adjoint action
places each integral cocharacter in the lattice above that apartment
point. Equivariance under \(a\) puts each such vector in the lattice of
the changed position. The composite \(a m^{-1}\) therefore passes the
depth-zero test there. `ToralDescent.integral_span` extends the test to
every integral geometric toral vector.

Finally, undo the chart change \(g\) on the left. The geometric element
\(g^{-1} a m^{-1}\) now satisfies the hypotheses of `facetToralDetection`
in the original chart. That theorem gives a rational position with the
required equivalence of all split bounds. This argument concerns root
coordinates. Central heights and tameness require additional steps.
