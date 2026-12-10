# Reduction of the normalized flat cocycle to compact-finite sections

Fix a normalized Kazhdan–Patterson intertwining family for the adelic cover, with the covolume-one measure and the ordered root-character and coroot commutator hypotheses of the smooth range theorem. Let \(F_f(\nu)\) be the flat family through an Eisenstein section \(f\). At a parameter \(\nu\) in the source strip for which \(b\nu\) is in the conjugate strip, `IsKPNormalizedIntertwiningFamily.flatValue_cocycle_of_compactFinite` gives
\[
 N_{ab}(F_f(\nu))=N_a(N_b(F_f(\nu)))
\]
for all smooth Eisenstein sections if this identity holds at the same parameter for every section finite under the archimedean compact preimage.

The smooth range theorem realizes \(N_b(F_f(\nu))\) as the flat value at \(b\nu\) through a smooth section of the conjugate inducing space. Its application to \(N_{ab}\) and \(N_a\) also gives continuity of both functions in the desired equality. The proof uses the preimage \(B\) of the standard archimedean compact group, embedded with identity finite component. Properness of the cover projection makes \(B\) compact.

A right average with an isotypic weight of \(B\) takes a smooth section to a compact-finite section. Indeed, the translates of the weight span a finite-dimensional space, and the translates of the averaged section come from applying the averaging integral to that space. The average preserves the Eisenstein section space. Commuting it with the flat twist and with each normalized value moves the average on both sides to the single input \(f\). The assumed equality for compact-finite sections gives equality of the resulting averages. Isotypic averages separate continuous functions, giving equality at every group element.

For a transposition \(s\), `IsKPNormalizedIntertwiningFamily.flatValue_swapSquare_of_compactFinite` applies this reduction to \(a=b=s\). The normalized value at the identity permutation is the original flat value, so the involution law on compact-finite sections implies the involution law on all smooth sections throughout the common strip.
