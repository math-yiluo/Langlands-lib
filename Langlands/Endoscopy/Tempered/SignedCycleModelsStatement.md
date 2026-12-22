# Cycle representatives of a fixed signed tensor class

`Langlands.Endoscopy.Tempered.SignedCycleModelsStatement` describes the
representation in the cycle charts of `BlockRegroupingStatement`. Its
application is to the fixed inducing classes in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, §1.7 p. 24,
§1.10 pp. 29–30 and Appendix D.2 pp. 181–182. It is a derived reduction
for applying a one-block comparison such as Lemma 6.3.1 on pp. 106–107.
The groups can be general linear groups with their pinned involutions.

For a finite family of blocks of widths \(d_k\), let the output at \(k\)
read the input at \(\sigma k\) of the same width, applying the given
involution when \(\epsilon_k\ne 0\). The statement assumes topological
groups indexed by width, with continuous involutions. It gives a common
chart \(\beta\) for the signed permutation, independent of the
representations. The output records the cycles and their signs, the
width-weighted parity, and the action by rotation with a possible twist at
the last output. The chart carries product Haar measure to the grouped
product measure. For subgroups with characters preserved by the
involutions, the chart sends the subgroup product into the cycle subgroups,
and the cycle inclusions lift to axes preserving the characters.

Suppose \(\alpha\) identifies a group \(L\) with the original block
product and transports \(s\) to this action. Let \(\pi\) correspond to
the external product of irreducible admissible representations \(\rho_k\).
If \(\pi\circ s^{-1}\simeq\pi\), then in the chart \(\beta\alpha\) the
class is the product over cycles of repeated copies of the first block
of each cycle. More precisely, the representative \(\tau_j\) is that block
pulled back by the width identification \(\kappa_j\). Both \(\tau_j\) and
its repeated product are irreducible and admissible. The first block has
an extension for the accumulated twist, and its character functional space
has the same `Module.finrank` before and after the width identification.

The reason for repetition is that detecting irreducible factors in the
rotated product gives successive equivalences along the untwisted arrows.
The last arrow then provides the extension. This uses fixedness and does
not require genericity, a self-duality assumption for each original block,
or an assertion about the scalar of a chosen extension. The comparison
with the paired operator still requires the character identity.
