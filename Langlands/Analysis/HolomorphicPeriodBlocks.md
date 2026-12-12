# Joint generalized eigenspaces for commuting period operators

Appendix A.1 of Casselman and Miličić, *Asymptotic behavior of matrix
coefficients of admissible representations*, Duke Mathematical Journal 49
(1982), 869–930, uses the simultaneous generalized eigenspaces of commuting
periods to write solutions in monodromy normal form. The algebraic step applies
to any commuting family of complex linear endomorphisms on a finite-dimensional
space.

`periodJointBlock` is the intersection of the maximal generalized eigenspaces
for one eigenvalue tuple. Mathlib's simultaneous triangularization theorem
shows that these blocks span. Membership in that supremum expresses each
vector as a finite sum of vectors from the blocks.

For an injective operator, every positive power is injective, so its
generalized eigenspace at zero is zero. Each operator preserves all the joint
blocks by commutation. Subtracting the eigenvalue from its restriction gives a
restriction of the nilpotent part on the corresponding generalized eigenspace.
On a nonzero block for an injective period, dividing by the eigenvalue gives
`periodBlockNilpotent`. These normalized nilpotent parts commute, and the
period is the eigenvalue times one plus its normalized nilpotent part.
