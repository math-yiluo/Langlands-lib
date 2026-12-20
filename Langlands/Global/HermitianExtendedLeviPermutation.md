# Rational right multiplication on extended Wigner tests

`planeWignerLevi` acts on tests by pullback under right multiplication
by $t^{-1}$ for a rational unit $t$. The phase action pairs right
multiplication by $t$ in the position variables with right multiplication
by $\theta(t^{-1})$ in the frequency variables. Every projection to one
diagonal coordinate and the hyperbolic pair gives `framePhaseLevi`.

The calculation extends the trace argument in `HermitianWignerLevi`.
The identities `extendedFramePair_right_left` and
`extendedFramePair_right_right` bring the factors outside the Hermitian
pairing. Cyclicity of the regular trace cancels them in each summand of
the polarization. Rational right multiplication preserves `planeHaar`
by `measurePreserving_continuousPlaneRight`, so `phaseWigner_change`
gives the precise change of variables for the Wigner function.

On the real factor the inverse linear map bounds the old norm in terms
of the transformed norm. On the finite factor the inverse homeomorphism
sends compact sets to compact sets. `IsPlaneRowTest.split` and
`HasWignerDecay.transport` therefore give stability of both conditions
on a Wigner test. The two inverse right multiplications induce inverse
permutations, and the change of variables proves `planeWignerCovariant_levi`.
