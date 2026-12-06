# The compact form on the Harris coefficient representation

The distinguished \(U(n)\) acts on the complex scalar extension of the
algebraic coefficient through `harrisPacketCoefficientCompactAction`.
`harrisPacketCoefficientCompactForm` averages a basis Hermitian form over this
group, using inverse translates and left Haar measure. Continuity and
positivity at the identity give positive definiteness, and left invariance gives
`harrisPacketCoefficientCompactForm_invariant`.

For a traceless skew-Hermitian matrix \(X\), the curve \(\exp(tX)\) belongs to
\(U(n)\). In the split complex coefficient chart its first derivative at zero
is \(X\) at the distinguished place and zero elsewhere. The derivative in the
second matrix is the negative signature transpose, and the multiplier is
constant one. The tangent equation identifies this jet with the scalar extension
of `harrisPacketDistinguishedLie D C X`. The coordinate-jet formula for algebraic
orbits then differentiates the curve by `D.coefficientLie`. Differentiating
invariance of the averaged form proves
`harrisPacketCoefficientCompactForm_skew`.

This is the compact real form of the finite-dimensional coefficient action
used in the unitary trick in Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, Chapter II, §3. The
construction takes place in the complex similitude chart, which realizes this
compact real form on the original algebraic coefficient module.
