# Galois equivariance of specialization at a finite place

The use of the geometric special fibre in §5 of Kottwitz's *On the λ-adic
representations associated to some simple Shimura varieties* (Invent. Math. 108,
1992, p. 661) starts with smooth proper cohomology comparison. Here the base is
the valuation subring of a number field at a finite place. The comparison uses
the valuation ring in the algebraic closure of the completion, the spectrum of
that algebraic closure, and the spectrum of its residue field.

`modelCohomologyPullback` pulls back along a scheme map over a fixed model, using
coefficients pulled back from a sheaf on the model. The canonical inverse-image
identification of those coefficients is compatible with composition. Consequently
the induced cohomology maps agree around a commuting square over the model.

`placeGeometricSpecializationIso` compares the global geometric generic fibre
with the geometric special fibre of a smooth proper model. Its coefficient
sheaf on the model is finite locally constant and is annihilated by a nonzero
integer invertible in the base ring. The isomorphism first pulls back to the
completed geometric generic fibre, then inverts pullback from the strictly
henselian model to that fibre, and finally pulls back to the geometric special
fibre. Each constituent uses smooth proper comparison with the canonical
identification of inverse images.

`placeGeometricSpecializationIso_equivariant` identifies pullback by a map of the
global geometric generic fibre with pullback by `placeGeometricSpecialMap`.
The generic map lies over the model and acts on the geometric base by
restriction of the local Galois element. The special map is induced by the
residue-field action. The identities of the ring maps for the
valuation ring, its fraction field, and its residue field give commuting
squares of schemes by the pullback universal property. Each comparison
intertwines pullback in the corresponding square, and reversing the middle
comparison preserves the intertwining identity.
