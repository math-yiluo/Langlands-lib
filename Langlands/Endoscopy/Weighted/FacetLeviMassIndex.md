# Haar masses from two intersection indices

Waldspurger, *Endoscopie et changement de caractéristique* (2009),
§6.9, formula (14), p. 1807 uses the inverse mass of a compact in a
Levi subgroup. Here the mass at the identity representative in
`FacetLeviMass` is expressed by indices.

For compact open subgroups \(B,K\) and a left invariant measure \(dg\),
`real_eq_relIndex_div_mul` proves
\[
dg_{\mathbb R}(K)
=\frac{[K:B\cap K]}{[B:B\cap K]}\,dg_{\mathbb R}(B).
\]
Apply `Haar.relIndex_mul_measure` to the open intersection in both
subgroups, pass to real values and cancel the finite nonzero index
in \(B\). With \(dg(B)=1\) this gives `real_eq_relIndex_div`.

`Inherited.At.volume_eq_relIndex_div` uses the base and current full
fixers as \(B,K\). `Inherited.Parabolic.leviMass_eq_relIndex_div` uses
their preimages under the Levi inclusion. These are compact open because
the inclusion on rational points is a closed embedding, and the base
preimage is the integral subgroup of the Levi model. This calculation
does not presuppose an intrinsic fixer description in the Levi.

If \(v\) and \(v_0\) agree on all ambient roots, the split bounds and
hence the full fixers coincide. `leviMass_eq_one_of_root_eq` then gives
mass one directly by normalization.
