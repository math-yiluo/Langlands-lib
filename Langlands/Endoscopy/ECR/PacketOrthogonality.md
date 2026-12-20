# The elliptic row at the identity and packet characters

This is a finite Fourier argument for a proposed packet. Its model is the elliptic orthogonality calculation in Arthur, *The Endoscopic Classification of Representations*, Lemma 6.5.3(b), Lemma 6.6.4 and Proposition 6.6.5, and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, (7.5.11) and Propositions 7.7.4–5. Starting with a character attached to each occurrence allows a shorter argument than the construction of the packet from transfer coefficients in those sources.

For a finite abelian group $B$, `RegularRow P w` says that the weighted sum of the characters of the occurrences equals the regular character. Multiplying by $\chi(-b)$ and summing over $b$ gives $|B|$ on the right. Orthogonality of additive characters gives $|B|$ times the total weight of the fibre over $\chi$ on the left. `RegularRow.fiber` cancels this nonzero factor. When every weight is a positive integer, the fibre has exactly one element and its weight is one. `RegularRow.unique` proves both conclusions. `pairing_of_regular` is the unit weight case.

For the elliptic application, write $m$ for the size of the parameter orbit and $m_\pi$ for that of a representation orbit. `EllipticRows` assumes a multiplicity-free packet, vectors $\theta_\pi$ with diagonal Gram coefficients $1/m_\pi$ on its labels, and the identity column of the elliptic orthogonality formula. For $c_b=\sum_i\langle b,i\rangle\theta_{\pi_i}$ the latter reads

$$m\,(c_0,c_b)=|B|\,\mathbf{1}_{b=0}.$$

It also assumes $m_\pi\mid m$ on these labels. This is the divisibility corresponding to Arthur's second integrality condition when the coefficient of a label in its own character projection is one. In the unitary case the orbit sizes are one. The first slot of the form is conjugate linear. Each coefficient at zero is one, so `EllipticRows.at_zero` gives $(c_0,\theta_{\pi_i})=1/m_{\pi_i}$. Consequently the positive integral weights $m/m_{\pi_i}$ satisfy the regular character formula. `EllipticRows.pairing` deduces bijectivity on occurrences and equality of the two orbit sizes at each label.

`pairing_of_elliptic` gives `PacketTable.PairingBijection` when the elliptic hypotheses hold for the table entry itself. The identification with transferred rows, multiplicity freeness, orthogonality and divisibility are inputs here. The argument does not infer the full orthogonal group statement from a statement about outer orbits on the special orthogonal group.
