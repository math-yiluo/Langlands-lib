# The twisted Euler–Poincaré principle

`twistedEulerPoincarePrinciple` proves `TwistedEulerPoincarePrincipleStatement`.
It identifies the trace of the Lefschetz density integral with the alternating
trace of the twisted maps on relative cohomology. The cochain trace argument
implements Labesse (1991, Proposition 12, printed pp. 615–616) with the
involutive twist and coefficient convention of Clozel (1991, proof of
Proposition 3.7, printed pp. 114–115).

The matrix involution preserves the maximal compact subgroup and determines
a Lie algebra homomorphism whose complexification is `dθ`. For each Hilbert
intertwiner, the proof differentiates the intertwining identity along the
real exponential and extends it complex-linearly. The two identities give
the coefficient map `TensorProduct.map IK θFK` on the tensor product of the
Harish-Chandra spaces.

The arguments are pulled back along the Lie homomorphism, and the
coefficients are postcomposed with an intertwiner from the pulled-back
actions. The compact compatibility and Lie compatibility give a relative
cochain endomorphism commuting with the differential.

The Hopf trace formula uses the cocycles as a submodule of the cochains,
and the coboundaries as a submodule of those cocycles. The Lean proof
transports the usual relative cocycles and coboundaries to these
submodules and restricts the relative differential to a surjection onto
the next coboundary space. Its kernel is the cocycle space. The
identification of the resulting quotient with relative cohomology carries
the chain map to the operator on classes given by the same pullback and
postcomposition. Compact averaging gives the trace-class integral with
trace equal to the alternating cochain trace. The Hopf trace equality then
gives the cohomology trace required by `HasTwistedEulerPoincare`.
