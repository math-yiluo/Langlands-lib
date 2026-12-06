# The trace of the split Hecke test on the Harris quotient

The definition `kottwitzProductTrace` takes a real test, a finitely supported
function on the finite-adelic coset space \(G(\mathbb A_f)/J\) for a compact
open level \(J\), and a unital ring homomorphism from its coefficient ring
to \(\mathbb C\). It uses the supplied product Haar
normalization and the compatible rational quotient measure to take the
operator trace of the compact quotient test.

The theorem `geometricValue_eq_kottwitzProductTrace` applies to a division
datum with a connected reductive rational group scheme. The norm-one
adelic comparison supplies the Hausdorff, locally compact and second
countable topology on the quotient group, as well as discreteness of
the rational subgroup and compactness of the rational left quotient.
The product measure hypotheses supply the two Haar invariances. The
compact quotient trace theorem then identifies the operator trace
with the value for any supplied compatible geometric package.

In `geometricValue_eq_kottwitzSplitHeckeTrace`, the real test is a packet
average and the finite test is the convolution of a global Hecke
element with a rational local element extended by the indicator of the
away level. The split-level comparison identifies that extension with
a finite Hecke element. Evaluating the product with the global Hecke
element at a coset and applying the given coefficient embedding gives
the specified finite test pointwise. This yields the specialization
of the geometric expansion in Kottwitz (1992), printed p. 660,
equation (4.1), to the split Hecke input.
