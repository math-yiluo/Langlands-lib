# Characters and the determinant on the full local spectrum

The restriction convention of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Remark 1.6.2(1)–(3), pp. 22–23, involves both components of the even
orthogonal group. `ResidualSpectrumStatement` states the local
representation-theoretic facts used to compare its two extensions in
the residual factor of the Levi identity on p. 30.

Take any key of a `PacketTable` with regular Haar measure on its full
group \(G\). The subgroup \(H\) denoted by `identity` is open. On the
**full** Schwartz–Bruhat space the distribution characters of the
admissible irreducible isomorphism classes are linearly independent.
`ComponentTests` asserts closure of the space under restriction by
the indicators of \(H\) and its complement and additivity of character
evaluation on pointwise sums.

Given a character \(\chi:G\to\mathbf C^\times\) equal to one on \(H\)
and minus one elsewhere, there is an involutive permutation of these
classes. Its model at \(\pi\) is equivalent to \(\chi\otimes\pi\).
On a test supported on component \(d\in\mathbf Z/2\) its character
equals \((-1)^d\Theta_\pi\). This is the `DetTwist` trace rule. The
regularity hypothesis allows the use of finite-family character
independence. The trace rule comes from weighting a test by \(\chi\).
No stability of a particular packet or rule for its pairing is asserted.
