# Aubert compatibility on the whole restricted representation

This module gives an alternative input for the exponent implication in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Lemma 7.2.3 p. 125 and Appendix C.1–C.2 pp. 165–168
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

Let $H$ have index two in $G$, with rational realization $D$ on $H$.
`D.RestrictsToAubertFunctor π π'` asks for an isomorphism of the rational
Aubert functor applied to $\pi|_H$ with $\pi'|_H$. This is a hypothesis on
the given full models. For irreducible $\pi$, `aubertRestriction_of_functor`
derives the constituent condition `D.AubertRestriction π π'` used by
`ComponentTransferStatement`.

* `aubertFunctor_simple` identifies the rational functor on an irreducible
  $X$ as an irreducible $Y$ satisfying `D.IsAubertDual X Y`. Choose a rational
  cuspidal series for $X$. The transport isomorphism `aubertFunctorIso` and
  `rationalAubertIsoSharp` identify the pullback of $Y$ with the corresponding
  sharp object. Irreducibility follows from that of the sharp object and
  reflection of irreducibility by pullback. The sharp class formula gives
  the signed equality, with sign $(-1)^{|I|}$ for the chosen series $I$.
* By finite-index semisimplicity every subquotient $X$ of $\pi|_H$ is a
  retract. Indeed, present it by a subrepresentation $B$ surjecting onto
  $X$. Extend the quotient map to the entire restriction and lift the
  identity of $X$ to $B$ using semisimplicity. The lift followed by inclusion
  is a section of the extension.
* Applying the functor preserves the identity composite. Composing with the
  comparison isomorphism gives a split injection of $Y$ into $\pi'|_H$,
  hence an actual subquotient. This works for each $X$ even when the
  restriction has two constituents.
