# Rationality of the transverse root

In the proof of Lemma 16.22, Step 1, p. 161, Halleck-Dubé shows
that twisted Frobenius preserves the exceptional root by choosing its
sign in a rational parabolic. Here the same argument works for each
absolute Galois element. `ToralPoint.GaloisCorrection` records a root
datum automorphism \(\theta\) above one such element \(\tau\). Its
action on characters differs from the given action by a Levi Weyl
element on the left, and \(Z(\theta x)=\tau(Z(x))\) for every character.
Rationality of a Levi orbit supplies such a correction for each
\(\tau\) by lifting a Weyl action on the lattice.

An invariant integral cocharacter cutting out \(M\) is fixed by every
Levi reflection. Its pairing with the exceptional root \(i\) is nonzero
and unchanged by \(\theta\). Thus the image root is outside \(M\)
and cannot be the opposite of \(i\). Its evaluation has order one by
Galois invariance of the valuation. Transversality leaves only \(i\)
itself. This proves `index_fixed`, `root_fixed` and `coroot_fixed`.
For a `ToralChart`, `transverse_character` applies this to the actual
Galois representation on the geometric character lattice.

The evaluation \(Z(\alpha_i)\) is consequently fixed by every Galois
element and comes from the base field. The normalization of the
extended valuation gives base order one. For an integral parameter
of an ordinary induction, `RootInduction.transverse_value_of_orders`
combines this with `transverse_of_orders` by projecting the representative
to the original Levi orbit. This last application assumes equal prime
characteristic prime to the ambient Weyl order and an invariant Levi cut.
