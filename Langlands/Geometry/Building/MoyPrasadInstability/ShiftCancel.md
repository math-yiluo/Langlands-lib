# Cancelling the uniformizer shift on real-depth Lie lattices

For nonnegative depths, periodicity expresses an increase of one in the
depth as multiplication by the maximal ideal. Cancelling its generator
\(\pi\) one power at a time reflects membership in the original lattice.

At real depth \(r\), the lattice is defined using the nonnegative shifted
index \(r+\lceil-r\rceil_+\) and the prescribed uniformizer power.
When \(n\ge\lceil-r\rceil_+\), cancellation first removes the excess power
at nonnegative depth and then uses the definition at depth \(r\).
To handle a strict lattice, take a depth \(s>r+n\) witnessing
\(\pi^n X\in\mathfrak g_{x,s}\). The same cancellation gives
\(X\in\mathfrak g_{x,s-n}\), which implies \(X\in\mathfrak g_{x,r+}\).
This proves `mem_plusReal_of_pow_smul_mem` using the periodicity and strict
depth conventions of Kaletha–Prasad, §13.3.1, p. 470.
