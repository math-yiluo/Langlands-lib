# Full and connected even orthogonal labels

Fix a finite good family $F$ with $\det(z)=0$. Write $B=F.\mathrm{SOEven}$,
$C=F.\mathrm{OEven}$, $i=F.\mathrm{evenMap}$ and $d=F.\mathrm{evenDet}$.
These are the occurrence quotients and maps of
`Langlands.Endoscopy.Packet.Occurrence` from AGIKMS (arXiv:2410.13504v3),
§1.5. `evenProjection` writes $d:C\to\mathbf F_2$ multiplicatively.
For a character $\xi$ of $B$, `EvenLabel F hz ξ` consists of the complex
additive characters $\tau$ of $C$ with $\tau\circ i=\xi$. This is the
restriction in `GoodFamily.onSOEven` applied to an individual pairing.
For example, a full packet occurrence gives an element of this fibre over
its own restricted pairing, including when other occurrences have that same
pairing.

`EvenLabelsStatement` states that $d$ is onto exactly when some occurrence
has odd dimension. There is one multiplicative isomorphism $k:B\simeq\ker d$
inducing $i$ on underlying elements. For every $\xi$ there is a bijection
$E$ from its fibre to `ComponentExtension` for $d$ and $\xi\circ k^{-1}$,
writing the latter character with values in $\mathbf C^\times$. It preserves
all complex values. For any character $\chi$ of the determinant group,
$E(\tau)$ twisted by $\chi$ equals $E(\sigma)$ exactly when
$\sigma(x)=\chi(d(x))\tau(x)$ for all $x$. The fibre assertion includes
the case of trivial determinant.

This is a derived comparison. `Langlands.Endoscopy.Packet.evenComparison`
identifies the linear kernel and gives the parity criterion. Converting
additive characters to homomorphisms on the multiplicative type and using
the fact that their values are units carries restriction and multiplication
pointwise. The comparison supplies the finite label convention used in the
cyclic extension argument of Kaletha (arXiv:2210.02519v2), §7.3, for the
setting of AGIKMS Appendix E.1. Identifying these quotients with the actual
centralizer components and constructing the real correspondence are separate
steps. This module states the comparison.
