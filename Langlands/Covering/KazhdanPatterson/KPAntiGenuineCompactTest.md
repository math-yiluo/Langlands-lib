# Anti-genuine compact averages

`kpAntiGenuineCompactTest` projects the normalized indicator of a compact open subgroup to the anti-genuine character. Its covariance is the general finite character projection identity in `AntiGenuineProjection`.

On a Hilbert space where the given finite group acts through the prescribed character, `heckeOperator_antiGenuineProjection` identifies the two integrated operators. Each summand of the projected integrand is a left translate of the original integrand, since the factor from the character is exactly the action on the vector. Integrability is preserved by translation and left Haar invariance cancels the normalization after summation.

Thus the test gives the orthogonal projection to the subgroup invariants by `kpCompactTest_projection`. For each nonzero vector some such test has nonzero image, since an ordinary compact average can move that vector by at most half its norm. These are local ingredients for detecting genuine summands with positive operators.
