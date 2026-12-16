# The weakly negative chamber of the full cuspidal parabolic

`CuspidalInductionStages.full_nonpositive` proves that the full exponent has
nonpositive real part on the trace dual of every positive restricted root
of the full parabolic. It is an internal consequence of the definition of the
refining parabolic by the negative real exponent and the nilradical identity
in induction in stages.

The linear equivalence `splitWeightEquiv` transports weights along an equality
of split parts. The commutator equations for root spaces and the trace pairing
are unchanged under this identification. Thus a root of the full parabolic
with strictly negative real pairing gives a root of the original split part
with the same root space and pairing. By the defining formula for the
refining parabolic, this space lies in its nilradical. The refinement formula
for the full nilradical includes the refining nilradical as a summand.

If a positive root had strictly positive real pairing, its negative would
therefore have its root space in the full nilradical. Independence of the
restricted root spaces makes that space disjoint from the sum over positive
roots. The negative is a root and hence has nonzero root space, a contradiction.
