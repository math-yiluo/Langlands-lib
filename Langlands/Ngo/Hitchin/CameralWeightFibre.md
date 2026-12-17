# Weight sums on the fibres of the split cameral family

`FramedFibre.fibre_sum` specializes the sum formula to `cameralDelta` at
a geometric point of the regular base. Here `special` is the pullback of
`regularParameter` along that point. Good characteristic passes to the
field of the point. Representability of the frame torsor and its local
nonemptiness imply surjectivity of the frame cover, since each member of
an étale covering factors through it.

`splitCameralFibre_geometry` gives a reduced one-dimensional Noetherian
fibre. By `splitCameralFibre_realized` its defect is the defect for some
normalization with a lifted action. Applying `coordinates` and `value_sum`
to that realization gives the claimed finite set and the sum on all its
finite enlargements.
