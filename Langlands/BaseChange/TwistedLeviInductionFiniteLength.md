# Admissibility and finite length of smooth induction inside a block Levi

`relInduced_isAdmissible` inflates the input along the relative Levi
projection, which is continuous, open and surjective. Admissibility passes
to this inflation. The quotient of the target Levi product by the relative
parabolic is compact, so `smoothInduced_isAdmissible_of_compactSpace` gives
admissibility of the induced action.

For `relInduced_finiteLength`, `ambientRelInductionStagesEquiv` identifies
induction of the relative induction to `GL_n(E)` with direct induction from
the finer standard parabolic. Direct unnormalized induction is normalized
induction of the input twisted by the inverse half modulus. The half
modulus has open kernel, so the inverse twist preserves smoothness as well
as finite length. `Parabolic.normalizedParabolicFiniteLength` then gives
finite length of the ambient induction using the characteristic-zero
local-field realization.

`Induction.isFiniteLength_of_smoothInduced` reflects this finite length to
the input of the outer induction. That input is the inflation of the
relative induction along the coarser Levi projection. The projection is
surjective, so the two actions have the same invariant subspaces, giving
finite length of the relative induction itself.

This argument derives finite length for unnormalized induction between
block Levi products from preservation of finite length by normalized
parabolic induction in Henniart–Lemaire (2011), II.5.5 (printed pp. 103–104).
