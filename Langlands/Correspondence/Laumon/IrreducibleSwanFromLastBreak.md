# The single slope and Swan sum of an irreducible ℓ-adic representation

`ladicGaloisLastBreak_lt_iff_upper_le_ker` applies to a finite-dimensional
ℓ-adic action of the absolute Galois group of a nonarchimedean local
field. It assumes continuity and irreducibility of the complex action
obtained by restricting to Weil and extending scalars along the given
embedding. For \(r>0\), the absolute upper group at \(r\) lies in the
Galois action kernel exactly when \(b<r\), where \(b\) is
`ladicGaloisLastBreak`. This follows from the positive Weil threshold
theorem and equality of the two threshold sets.

`slopeSummand_eq_ite_ladicGaloisLastBreak` also assumes ℓ-adic continuity
and irreducibility of the Galois action itself. For the identity
embedding of the absolute Galois group, `slopeSummand` at a real index
\(\mu\) is the whole space if \(\mu=b\) and zero otherwise.

The proof uses stability of the fixed subspace and the coinvariant
kernel for a normal subgroup. When the subgroup acts nontrivially,
irreducibility makes the fixed subspace zero and the coinvariant
kernel the whole space. When the subgroup acts trivially, the fixed
subspace is the whole space and the coinvariant kernel is zero.
Continuity makes the Galois action kernel closed, so triviality on
every upper group above an index extends to their closed supremum.

If \(b=0\), wild inertia is trivial on the action and the zero
slope summand is the whole space. If \(b>0\), the group at \(b\)
acts nontrivially and the closed supremum above \(b\) acts
trivially. The slope summand at \(b\) is again the whole space.
At a positive index below \(b\) the fixed subspace for the closed
supremum is zero, and at a positive index above \(b\) the
coinvariant kernel is zero. When \(b>0\), the group at \(b\) also
witnesses the nontrivial action of wild inertia, so the zero slope
summand vanishes. Negative indices give zero by definition.
`ladicSwan_eq_rank_mul_galoisLastBreak` then evaluates the Swan sum
at its sole possible contributing index to give the rank times \(b\).

This derives the irreducible formula from the definitions of slopes
and Swan conductors in `laumon-1987-fourier-weil`, SHA-256
`c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`,
(2.1.2.3)–(2.1.2.5), printed p. 152 (PDF p. 23).
