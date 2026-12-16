# The positive Borel and its radical in the principal grading

Let `p : SplitPinning G` be a split pinning over a field. The cocharacter
`p.positiveGm` of `G` comes from `p.positiveCocharacter` in the pinned torus.
Its pairing with every root is a positive integer multiple of root height,
with the same multiplier for all roots, by
`SplitPinning.latticePairing_root_positiveCocharacter`. The sign is taken
in the integers, before passing to the field.

`principalBorel p` and `principalBorelHom p` use the actual affine dynamic
parabolic of this cocharacter and its map to `G`. The positive unipotent
subgroup and map are `p.positiveUnipotent` and `p.positiveUnipotentHom` of
`Langlands.GroupScheme.Reductive.SplitBorelCell`. The Borel named
`p.negativeBorel` in that module uses the opposite cocharacter.
`principalBorelLie p` and `principalUnipotentLie p` are the submodules of
\(\operatorname{Lie}G\) obtained by testing the corresponding subgroup
ranges on dual numbers at the identity.

`PrincipalBorelIdentificationStatement` asserts that the positive parabolic
is a geometric Borel \(B\) containing the pinned maximal torus. It asserts
that the positive unipotent subgroup \(U\) factors through \(B\) as its
unipotent radical, both over the field and geometrically. It also states
\[
 \operatorname{Lie}B=\sum_{n\ge 0}\mathfrak g_n,\qquad
 \operatorname{Lie}U=\sum_{n>0}\mathfrak g_n,
\]
where \(\mathfrak g_n\) is `principalGrade p n`. Each simple root vector
and their sum belong to \(\operatorname{Lie}U\).

## Origin

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1 p. 8 and §1.2 p. 9, from the choice of \(T,B\)
to the pinning and the observation following Lemma 1.2.1,
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The comparison is an internal step translating a pinning given by a root
base into the Borel convention of the paper. It uses the regularity of the
cocharacter and the description of the dynamic subgroups by the signs of
their weights. It is stated over arbitrary fields, independently of the
characteristic bound used for the principal action. This module contains
the statement only.
