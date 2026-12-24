# Pullback of a section of a condensed module

Let $N$ be a module over the condensed $\overline{\mathbf Q}_\ell$
coefficient ring on the pro-étale site of a scheme $Y$. The map
`sectionΓ` evaluates a module morphism $s:\mathbf 1\to N$ on the unit
of the ring and identifies the value over the terminal object with a
global section of the underlying abelian sheaf. Over a field this is
the evaluation in [FieldSections](FieldSections.md) followed by the
terminal-object identification.

`sectionΓ_comp` gives naturality in $N$. For $f:X\to Y$ the formula
`sectionΓ_pull` identifies the pullback of the underlying abelian
section, transported by the forgetful comparison, with the evaluation
of $\mathbf 1\simeq f^*\mathbf 1\xrightarrow{f^*s} f^*N$.

The proof first computes the pullback of an abelian section as the germ
over the terminal object. The monoidal adjunction rewrites the adjunction
unit on this section, and the terminal-object isomorphism cancels its
inverse. For a module section one must also compare the ring units.
Composing with the inverse monoidal unit comparison reduces this to the
unit law for the coefficient ring map. Here we use the monoidal
structure `CondensedRing.monoidal_upperStar` of the module pullback,
as in `CondensedRing.upperStarSectionMap`.

This is an auxiliary calculation for comparing generic representations
via germs in the extension argument of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §7.7, proof of Proposition 7.7.4. The pro-étale
comparison is derived here.
