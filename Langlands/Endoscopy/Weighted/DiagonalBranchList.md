# Enumerating the auxiliary branches of a transverse section

The comparison uses a single factor for each exceptional place of the quotient. Several points of the cover can have the same contraction. To avoid counting a place several times, `BranchList` enumerates the lower support and then chooses a point of the cover over each entry. The fields `nodup` and `complete` impose the enumeration condition on the subtype of exceptional places. The lemmas `lower_nodup` and `mem_lower` give the corresponding statements for the underlying ideals.

For a liftable jet in prime characteristic the support is finite by `exceptionalPlaces_finite`. Enumerate the finite subtype, lift each maximal ideal by integrality, and apply `closedBranch_nonempty` at the chosen point. The resulting branch has the required contraction, so `ClosedBranch.exceptional_order` gives the bounds $0 < v(\Delta) \le 1$ for transverse sections.

The separate branch `splitAuxiliary` keeps the marked series at infinity and uses the trivial quotient of the local Galois group. This is possible because the deck action at that branch is trivial. The quotient group lies in the same universe as the groups at the exceptional places, and `split_order` gives $v(\Delta)=0$ there. This degree-one branch is available even for empty exceptional support.
