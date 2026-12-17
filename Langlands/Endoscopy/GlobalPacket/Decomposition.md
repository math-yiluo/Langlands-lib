# From localized GL tensors to occurrence data

Arthur §1.4 pp. 39–40, especially (1.4.16), and Mok §2.4 pp. 30–31, especially (2.4.24), use localization of parameters to map centralizers. We compute the induced scalar signs in the occurrence presentations of AGIKMS §1.5 pp. 20–21. This gives a sufficient input to [component localization](Localization.md) for the classical groups and at nonsplit unitary places.

## Equivariant decomposition

Fix local GL classes `f`, a conjugation datum `D` on the Weil group and a required sign $\epsilon$. Use trivial conjugation for ordinary duality. As in Mok §§2.2–2.3 pp. 11–15 and 18–19, the conjugation acts trivially on the special linear factors. A `GoodPiece` is an irreducible matrix representation of the local Arthur source with an invariant pairing of parity $\epsilon$ in the sense of [HasParity](../Parameter/ConjugateDuality.md).

For every global parent $i$, `Decomposition` takes a representative $\phi_i$ of the prescribed local L-class. Its Arthur tensor is the [block representation](../Parameter/BlockRealization.md) of length $n_i$. The lemma `block_class` checks its enlarged parameter class against the local block. The decomposition supplies an equivariant linear isomorphism

$$
V_{\phi_i\boxtimes S_{n_i}} \simeq
\bigoplus_{p(j)=i} V_{a_j} \;\oplus\; V_{b_i} \;\oplus\; V_{b'_i}.
$$

The $a_j$ are good occurrences. The two remaining actions are intertwined with one another's conjugate dual via the matrix in `paired`. For each remaining space `NoGoodPiece` requires every intertwiner from a good irreducible to vanish. This allows wrong-parity pairs as well as pairs of inequivalent dual constituents. The local correspondence, choice of correct sign, existence of this decomposition and identification with the group centralizer are inputs to the application.

## Consequences

`localization` takes the kernel relation of the map to dimension and enlarged conjugacy class. Thus even isomorphic occurrences from different parents give the same generator, while retaining distinct indices. The identity `scalar` projects a scalar sign through the chosen linear isomorphism and gives exactly $x_{p(j)}$ in additive sign coordinates.

Taking complex dimensions on both sides and converting the sum over the fiber to a filtered sum proves `pairedRemainder`. The common dimension $m_i$ of the two remaining spaces enters as $2m_i$, so `determinant` follows by reduction modulo two. For a family of decompositions with possibly different local sources at each place, `even_selection` applies [the connected test](Selection.md) using these dimension equalities. Its hypotheses still include the restricted packet occurrence and the sign laws on pair factors.
