# Finite congruence marks on a curve

`CongruenceLift.curve_mark` applies the closed mark construction to a smooth
proper geometrically connected curve over a field. Given a homomorphism of
affine commutative group schemes with smooth source that is invertible on a
nonempty open, there is a finite flat finitely presented closed mark over
the field for which the unique lifting property holds on all tests flat
over the curve. The assertion concerns points agreeing along the mark with
the image of some point of the source.

Smoothness and geometric connectedness imply integrality. The curve is
Noetherian and has dimension one, so the closed mark avoiding its generic
point has finite support. Its structure map to the field has finite fibres
and is locally of finite type, hence locally quasi-finite. Quasi-compactness
and the Artinian base imply finiteness. Flatness is automatic over a field,
and finite type gives finite presentation over this Noetherian base.

`picard_of_reductions` applies this construction to the hypotheses of
`PicardModelComponentsStatement`, then uses `MarkedReduction.bijective`.
This is a conditional reduction. It assumes that for a finite closed mark
with the lifting property on flat tests, one can lift the framed torsors
in the sense of `FibreLifts` and compare two reductions with the same image
frame in the sense of `Determines`.
