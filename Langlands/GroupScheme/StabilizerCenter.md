# The centre in a family of stabilizers

Let a group scheme $G/S$ act on $X/S$ by $b$. Let $z:Z\to G$ be a
closed subgroup representing the full scheme-theoretic centre. Suppose
that `center G ≤ b.kernel`, so central points act trivially after every
change of test scheme. The construction applies over any scheme $S$.

`stabilizerHom_represents` reads the representing property of the
universal stabilizer $I\subset G_X$ from its construction.
`centerRange_le_stabilizer` uses base change of the pointwise range
of $z$ and applies the kernel hypothesis to the tautological point of
$X$. These give `centerToStabilizer b z hz hb` by the universal property
of a represented subgroup, a homomorphism $Z_X\to I$.

For $x:T\to X$ over $S$, `centerToFibre b x z hz hb` is the inverse of
the pullback comparison $x^*Z_X\simeq Z_T$ followed by the pullback of
this homomorphism. Its codomain is $x^*I$. In particular $T$ may be a
base carrying a section of an invariant map, or the spectrum of a field.

`StabilizerCenterStatement` states that the universal map composed
with the stabilizer inclusion equals $z_X$, and that the map over $T$
is the unique factorization of $z_T$ through `fibreHom b x.left x.w`.
It also states that for every $a:U\to T$ over $S$, the map pulled
back along $a$ agrees with the map for $x\circ a$, via the canonical
comparisons on both source and target. This file states these identities
without proving them.

The construction generalizes the canonical centre homomorphism of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §2.3, Corollaire 2.3.2, printed p. 32
(`ngo-2010-fundamental-lemma-published`, `Published - IHES 111 (2010).pdf`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The argument here uses `SchemeActionStabilizer`, `SchemeAction.kernel`
and `SubgroupFunctor.IsRepresentedBy.factorHom`. Triviality of the centre
action in the adjoint case and surjectivity on components are separate
questions.
