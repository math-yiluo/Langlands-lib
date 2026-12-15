# A packet as a finite family with characters

In `Langlands.Endoscopy.Packet`, a `PairedPacket Irr B` has a finite type
`Occ`, a label map to `Irr`, and a character `pairing i` of the additive
commutative group `B` for each occurrence `i`. All three types may live in
independent universes. The caller supplies the type of irreducible classes.
For instance one can use unitary classes as in AGIKMS §1.6, or impose
unitarity later on labels of a packet over all irreducible classes.
`Matches` compares packets by a bijection of occurrences preserving both
maps after specified equivalences of labels and groups.

## Two meanings of descent

For `F : GoodFamily ι` the pairing in §1.6 is modeled by taking `B = F.Full`.
`AddChar B ℂ` maps addition to multiplication and zero to one. On the finite
elementary abelian group `F.Full`, every value squares to one, so these are
precisely the sign characters of the finite discrete group. For an arbitrary
`B` the construction imposes no sign or topology condition.

* `CharacterDescends q χ` asks for a character on the target whose pullback
  along the given additive map `q` equals `χ` pointwise. `DescendsAlong`
  asks this for each occurrence. `F.PacketDescends` uses the projection
  $A_\psi\to\mathcal A_\psi$. In the other direction `F.onOccurrences`
  pulls the quotient characters back to $A_\psi$, so they can be evaluated
  on the elements in (ECR1) and (ECR2).
* `ConstantOnFibers` asks for agreement of the characters of occurrences
  with the same irreducible label. This is a separate condition. Neither
  injectivity of the character assignment nor constancy on label fibers
  is assumed.

For the even orthogonal case `F.onSOEven hz` restricts characters along
`F.evenMap hz`. This realizes the character restriction in Remark 1.6.2(1).
The label map is unchanged. Mapping an orthogonal representation to the
outer orbit of a special orthogonal constituent is a separate operation.

## Fiber sums

As in the proof of Lemma 1.10.2, `P.Fiber σ` consists of the occurrences
labeled by $\sigma$, `P.multiplicity σ` counts them, and
`P.MultiplicityFree` says the label map is injective. The coefficient
`P.fiberSum σ b` is
$\sum_{i\, :\, P.\mathrm{label}(i)=\sigma}\langle b,i\rangle$.
It counts all occurrences even if the characters differ. Neither induction
hypotheses nor the local intertwining relation enter the packet data.

## Source

AGIKMS §1.6, pp. 21–22 (multiset, pairing, ECR and Remark 1.6.2(1)),
and §1.10, pp. 30–32 (pairings in the intertwining relations and the
multiplicities and grouped sums in Lemma 1.10.2). The general pullback and
reindexing predicates express these operations on indexed finite families.
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3`, folder SHA-256
`f6f6af43b252725eb21cf10016a5b2017d52f439438f66f0df99aebc883c2042`,
`Atobe-Gan-Ichino-Kaletha-Minguez-Shin--Local intertwining relations and co-tempered A-packets--2024.pdf`,
PDF SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
