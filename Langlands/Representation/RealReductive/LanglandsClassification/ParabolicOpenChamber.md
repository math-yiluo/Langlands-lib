# A parabolic pair from a vector in its open chamber

For \(H\) in the split part of a parabolic pair, the \(\mu\)-eigenspace
of \(\operatorname{ad}H\) in the Lie algebra is the sum of the root
spaces whose root takes value \(\mu\) at \(H\). The proof separates the
root space decomposition according to that value and uses independence
of distinct eigenspaces.

If \(H\) belongs to the open chamber, every nonzero root has the same
sign there as at the distinguished regular element. This follows for
negative roots by applying chamber positivity to their negatives.
The zero eigenspace therefore gives the Levi Lie algebra, and the sum of
the positive eigenspaces gives the nilradical.

`parabolicOpenChamberDeterminesSubgroups` applies these descriptions when
two open chambers contain the same ambient vector. The common Levi Lie
algebra determines the split part as the fixed subspace of its center
under the positive involution. Its sum with the common nilradical determines
the parabolic subgroup by the normalizer definition. The common split part
determines the Levi subgroup by centralization and then the zero Levi
subgroup by the same character-square condition.
