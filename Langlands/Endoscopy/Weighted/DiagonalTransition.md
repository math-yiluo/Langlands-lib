# Transition between the diagonal charts

Write \(A_s\) for the split coordinate ring of chart \(s\), with parameter
\(t_s\) and roots \(z_{s,\sigma}\). For \(s\ne r\), `changeChart` is the
map from \(A_s[1/t_s]\) to \(A_r[1/t_r]\) given by
\[
 t_s\longmapsto t_r^{-1},\qquad
 z_{s,\sigma}\longmapsto z_{r,\sigma} t_r^{-1}.
\]
The two coefficients in each diagonal equation exchange places on changing
charts. Multiplication of the equation in chart \(r\) by \(t_r^{-n}\)
therefore verifies the substitution in chart \(s\). The image of the
parameter is a unit. This extends the map to the localization, and the
reciprocal of the parameter maps back to the other parameter.

Equality of ring maps from the localization can be checked on the field,
the parameter and the root variables, by uniqueness of localization lifts
and the chart presentation. On these generators, changing charts twice
gives the identity, and changing charts commutes both with Galois transport
and with the cyclic scaling of the roots. Transport and scaling also commute
on this open.

Taking the fixed subalgebras gives `Overlap`. By
`awayFixedMap_localization`, the restriction `restrictPatch` from the
descended chart is localization at its parameter. The mutually inverse
changes of coordinates restrict to the isomorphism `transition` over
the ground field. `transition_parameter` says the two restricted
parameters multiply to one after this identification, and `transition_deck`
gives compatibility with the descended cyclic transformations. These are
the ring maps for identifying the two principal opens.
