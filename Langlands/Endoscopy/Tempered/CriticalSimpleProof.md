# Cyclic images on the centre modules

`criticalSimple` uses the same calculation for the ambient and
endoscopic `CentreModel`. The ambient model uses the full ambient
centre. For the endoscopic one the inclusion of dual centres is used
before taking fixed points.

In the split model choose the whole group \(W\). In the quadratic model
choose the index two subgroup \(H\) in the product description. In each
case `HasLifts` and surjectivity of the matrix coordinates give, over
each element of \(H\), a lift commuting with the full ambient dual.
Every other lift differs by an element of that dual and therefore also
centralizes the ambient dual centre.

For either action \(\rho\), project \(W\) to the absolute Galois group
and then to its quotient by \(\ker\rho\). Density and openness of the
kernel give surjectivity onto the quotient. For \(w\in H\) take a lift
in the group for the chosen model. Conjugation fixes the centre, so the
action formula of the model implies that every evaluation character
is unchanged under \(w\). These evaluations exhaust the complex
characters. Apply `Rigid.PairingKernel.eq_zero_of_forall_character` to
the difference between a module element and its transform. It follows
that the quotient map factors through \(W/H\), cyclic of order one or
two. Its image is cyclic as well.

The endoscopic section gives lifts for both groups.
`Delta.fixedH_le_centreH` and `Delta.center_inf_fixedH_le` give the
required fixed-centre inclusion. The ambient model and finiteness of
the outer group are retained from the hypotheses.
