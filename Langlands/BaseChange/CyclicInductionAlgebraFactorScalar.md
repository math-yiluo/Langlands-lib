# Central scalars in the cyclic induction transfer factor

`CyclicInductionAlgebraFactorScalarStatement` gives the scalar transformation
law for the transfer factor over a nonzero commutative `F`-algebra `E` with a
basis indexed by `Fin d`, where `F` is a field. For `c : Fˣ`, multiplication
of `γ ∈ GL_m(E)` by the scalar matrix of the image of `c` multiplies the
factor by `κ(c)^(m²·pairCount d)`. Here `pairCount d` counts the pairs
`i < j` in `Fin d`.

The law extends the scalar formula of Henniart–Herb, *Automorphic Induction
for GL(n) (over Local Nonarchimedean Fields)*, §4.2 (printed p. 148), to the
finite algebra formula used at all places in §§7.4–7.6 (printed pp. 165–166).
The Lean proof uses the definition of the phase by descent of the resultant
product times the chosen scalar. The calculation applies to every matrix
in the upper general linear group and every choice of the phase scalar.

The restriction embedding sends a lower scalar to the corresponding scalar
matrix in `GL_(md)(F)`. Multiplying by a scalar leaves the lower Weyl
discriminant unchanged and cancels in the entries of the upper adjoint
matrix, so the discriminant ratio is invariant. On the phase side, the
unit scaling identity for characteristic polynomials follows by substituting
in the characteristic matrix and taking determinants. Scaling every root
by the same unit multiplies each resultant by the unit to the power `m²`.
All entrywise algebra automorphisms fix the scalar, so the product of the
resultants acquires the factor to the power `m²·pairCount d`. Absorbing this
power into the phase scalar gives the character multiplier by
`algebraInductionTransferFactor_scaleEigenvector`.

The second assertion applies the law to `cyclicInductionPlaceFactor` at
each infinite place of a number field and a finite-order unitary Hecke
character. If a positive integer `n` kills the character, every square of
a unit at the place has an `n`th root in the local units. The proof uses
the positive real root at real places and algebraic closedness at complex
places, through the ring equivalences for the completions. The local
character therefore takes the value one on these squares. This gives
invariance under multiplication by the upper image of a lower scalar
square. `HeckeCharacter.HasNormKernel.hasFiniteOrder` supplies the finite
order hypothesis for the characters with norm kernel in cyclic induction.
