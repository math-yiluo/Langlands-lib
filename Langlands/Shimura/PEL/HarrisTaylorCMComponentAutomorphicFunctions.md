# Automorphic functions on the compact real quotients at a Harris level

`cmHarrisRealPoint` is the real similitude point with a given Harris
matrix coordinate, obtained from the inverse of the real chart; it is
multiplicative. For chosen representatives \((t_i,g_i)\), restrict a fixed-character,
level-invariant automorphic form to \(x\mapsto f(t_i x,g_i)\) on the
unitary group, using the inverse of the real chart to evaluate the
original form. The function is continuous because the form is smooth in
real algebra coordinates. The arithmetic subgroup \(\Gamma_i\) acts by
left translation. Rational invariance and invariance under the finite
level show that the restricted function descends to
\(\Gamma_i\backslash G^1\).

For a transporter with finite element \(a\), write \(ga=\gamma_f g'k\)
and \(t=\gamma_\mathbb R t' s z\) in the source and target frames.
Then \(f(t x,ga)=\chi(z) f(t' s x,g')\) for forms at the target level.
Rational invariance removes \(\gamma\), finite level invariance removes
\(k\), and the fixed positive central character supplies \(\chi(z)\).
With the identity transporter, the component atlas supplies such
frames for every adelic point, which proves injectivity of the family
of restrictions.

In the identity exponential chart translated to a point of the unitary
group, the restricted function is locally the composition of a smooth
extension in real algebra coordinates with the matrix exponential and
matrix multiplication. This gives
`cmHarrisAutomorphicSmoothRestriction` into the smooth functions on the
same left quotients. The map intertwines right translation by the
norm-one compact stabilizer with the actual archimedean stabilizer
action, using the real chart to include the former into the latter.

This is the restriction of the actual finite-level forms used in
`SimilitudeAutomorphicCharacter`. The use of a fixed real central
character follows Borel–Jacquet, *Automorphic Forms and Automorphic
Representations*, §§4.3 and 4.6, pp. 195–197. For the component
coordinates and right finite-adelic transport, see Harris–Taylor, *The
Geometry and Cohomology of Some Simple Shimura Varieties*, III.1,
pp. 91–92.
