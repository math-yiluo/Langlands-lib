# Common choices at the prescribed initial image

`Langlands.Endoscopy.TransferFactor.Weil.quasiSplitChoiceExists` proves
`QuasiSplitChoiceExistsStatement` of
[ChoiceExistenceStatement](ChoiceExistenceStatement.md). It constructs the data
of [Relative](Relative.md) for the initial image, following Langlands and
Shelstad, *On the definition of transfer factors*, §§1.3, 2 and 3. The tori,
inclusions, maximality proof for $T$, isomorphism $f:T_H\to T$ and point
$\delta_H$ in the conclusion are the given ones.

Take the conjugating isomorphisms $e,e_H$ from admissibility. To work on one
lattice, view $T$ in $H$ by $i_H\circ f^{-1}$ and use $E=f_K\circ e_H$ as its
conjugating isomorphism. Admissibility gives $E_*y=e_*\ell(y)$.
For each pinned endoscopic root $\beta$,
[WeilEndoscopicRootCorrespondence](WeilEndoscopicRootCorrespondence.md)
gives a pinned ambient root $\alpha$ with
$$
  \ell(\beta^\vee)=\alpha^\vee,\qquad
  \langle\beta,y\rangle=\langle\alpha,\ell(y)\rangle.
$$
The first equality matches the transported coroots. The second matches the
transported roots by perfectness. Pulling a character back along $f_K$ now
identifies the transported endoscopic roots with `rootFinsetFrom` in both
directions.

Index each pairing by its actual roots. The pinned dual groups supply simple
Tits lifts, and [ChoicePairing](ChoicePairing.md) transports the pairings, bases
and dual splittings. The preceding matches give `IsRootSubpairing`.
Compatibility of the pinned dual tori and admissibility give one embedding
$j(t)=j_H(t\circ E_*)=j_G(t\circ e_*)$. Transport a preimage of the endoscopic
element under $j_H$ to get $s_T$ with $j(s_T)=D.s$.

Use [ChoiceCharacters](ChoiceCharacters.md) for the $a$-data and χ-data, including
evaluation with the specified Artin family. Restrict the Weil χ-data to the
endoscopic roots. The two resulting χ-embeddings give ΔIII₂ by
[ChoiceChiEmbedding](ChoiceChiEmbedding.md), using the correspondence only for
the torus $T$ and pairing at the class of $f(\delta_H)$. Finally
[ChoiceValues](ChoiceValues.md) gives ΔI and ΔIII₁ for the cover with exactly the
given inclusion of $T$. The initial image already has the required representative,
so this construction does not use strong regularity.
