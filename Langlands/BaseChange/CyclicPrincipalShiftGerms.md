# Compact germ comparison under a principal-unit shift

`cyclicZeroRotationOrbital_pairing` evaluates the normalized parahoric
orbital integral in the compact germ expansion at slope zero. The
prescribed-slope cutoff fixes the zero rotation test. The sign in the
rotation pairing at slope zero is \(1\), so the orbital value equals
`howeGermShapePairing` of the germ coefficients and the unscaled shape.

`CyclicPrincipalShiftGermsStatement` considers principal-unit shifts
\(\gamma=\eta(1+x)\) and \(\gamma'=\eta'(1+x')\) at ranks
\(N=ers\) and \(n=es\). It uses the compact germ expansions at slope
zero for \(\gamma,\gamma'\) and at slope \(k/e\) for \(x,x'\), with
quotient measures transported along the equalities of centralizers.
Write \(A=q^{(N-n)krs/2}\) for the residue power in the prescribed-slope
orbital comparison. If \(D'A^{-1}=D\), \(D'\ne 0\), and multiplication by
\(D'\) matches the shifted germs, multiplication by \(D\) matches the
slope-zero germs. The Lean hypothesis on the scalars is \(DA=D'\).

The proof uses `parahoricOrderSliceOrbitalShift` in each field to
identify the orbital values on the zero rotation tests with those
on the order slices. `cyclicSlopeOrbitalComparison` compares the latter
with factor \((D')^{-1}A\). Multiplication by \(D\) cancels that
factor. The resulting equality for all shapes determines the germ
coefficients by `howeGermShapePairing_injective`.

This is the principal-unit step of Waldspurger, *Sur les intégrales
orbitales tordues pour les groupes linéaires*, VII.5 and VIII.1(ii),
expressed with a scalar relation for the transfer-factor shift in VII.6.
