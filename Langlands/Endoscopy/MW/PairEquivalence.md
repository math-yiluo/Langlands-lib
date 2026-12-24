# Equivalences of embedded twisted Levi pairs

`Langlands.Endoscopy.MW.PairEquivalenceStatement` gives the dual group
part of Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.3.1 (8), pp. 54–55, and I.3.2, pp. 58–59. These are
the equivalences and automorphisms used in I.4.11 (1), p. 95.

`LeviEmbedding` records a twisted subgroup in ambient matrix coordinates.
Its twist representative lies in the ambient twisted dual coset and
normalizes the subgroup. The twisted L-space `space` is the right
translate of the subgroup by this representative. `DualSubgroup.embedding`
is the case of a common representative. The construction allows different
choices for the two embeddings and does not need a common standard
parabolic. The conclusions apply also to embedded twisted subgroups with
these properties beyond the geometric Levi case.

A `LeviPair` consists of such an embedding and an endoscopic datum for it.
`LeviPair.IsEquivalence` requires an ambient dual element \(x\) to conjugate
the first Levi dual to the second, conjugate the first endoscopic subgroup
to the second, and send the first parameter to the second up to left
multiplication by a central element of the second Levi dual.
`LeviPair.Equivalent` asks for existence of such an element. These elements
compose and invert, give an equivalence relation, transport the full Levi
L-subgroup and its twisted space, and preserve ellipticity.

`LeviPair.aut` stabilizes the dual Levi, the endoscopic subgroup and the
central coset of the parameter. The theorem identifies this group with the
self-equivalences. Write \(N\) for `LeviEmbedding.normalizer`, the
stabilizer of the twisted L-space in the ambient dual. Then
\(\widehat M\triangleleft N\). For a pair \(P\) with datum \(D\),
\[
 \operatorname{Aut}(P)\cap\widehat M=\operatorname{Aut}(D).
\]
The theorem identifies the kernel of the natural map from
\(\operatorname{Aut}(P)\) to \(N/\widehat M\) with this subgroup. Its
image is the dual Weyl subgroup of the pair in the exact sequence of
I.3.2. Identification with rational transporters, relevance and actions
on spaces of test functions are separate from this assertion.
