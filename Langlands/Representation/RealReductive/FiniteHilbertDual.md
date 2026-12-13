# The finite-dimensional contragredient

`HilbertRepresentation.finiteDual` gives the continuous complex-linear dual
of a finite-dimensional Hilbert representation the inverse transpose action.
The Hilbert structure is the one induced by Riesz duality from
`HilbertContinuousDual`. Joint continuity follows by embedding the dual in a
finite product of copies of the scalar field by evaluation on a basis. Each
component is continuous by continuity of evaluation, inversion and the
given action.

`RealReductiveGroup.isEquivalent_finiteDual` identifies its canonical
Harish-Chandra module with `GKModule.finiteDual` of the original canonical
module. This supplies a group realization of the dual used in the adjunction
for tensoring by a finite-dimensional representation. Compare the tensoring
functor in Knapp, *Representation Theory of Semisimple Groups* (1986),
§X.9, printed p. 378.

The linear equivalence `finiteDualHarishChandraEquiv` uses that the two
Harish-Chandra spaces are the full spaces and all functionals are continuous
in finite dimension. Restriction to the compact group gives the algebraic
dual action directly. For a real Lie algebra element $X$, differentiate
$$(F^\vee(\exp(tX))\ell)(x)=\ell(F(\exp(-tX))x)$$
at zero. Uniqueness of the derivative gives the negative transpose action.
Complex linearity extends the identity from real elements to the entire
complexified Lie algebra.
