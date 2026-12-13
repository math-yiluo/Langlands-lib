# Interpolation in the star realization

This module combines the section average of `kpFactorizableSectionsStatement_holds`,
the local expansions of `KPThetaLocalExpansion`, and the spherical line theorem
of `KPThetaFiniteSphericalLine`. It provides the evaluation model used to descend
to finite exceptional images.

## A common realization

`starSpace` is the intersection of the induced function space for a star
character with the vectors finite under the infinite compact subgroup.
`restrict_average` restricts a translation-equivariant equivalence of spaces of
functions to their finite vectors. It applies preservation of finite orbit span
to the equivalence and to its inverse. On the restricted space the intertwining
identity is asserted whenever the translated input belongs to that space.

Given a nonzero compact-finite section, `exists_star` chooses one family of local
maximal abelian subgroups and one compatible star character. The power center
commutes with the torus, and the adelic Stone–von Neumann properties and the
nonzero section give the character and the quotient measure for the section
average. Restricting the resulting equivalence gives an equivalence with
`starSpace`. By `average_factor`, each input having infinite factor \(a\) has
output on restricted families of the form \(b(x_F)a([x_\infty])\). The same
equivalence works for all those inputs.

## Local evaluations

At each finite place, `star_expansion` builds the principal series character
by restricting the star character. The local cover equivalence identifies the
unipotent groups and the torus subgroups, and the local half modulus agrees
with the adelic half modulus on the embedded group. These supply the hypotheses
of `nonempty_expansion`.

* `selected_expansion` compares the resulting central character with that of a
  prescribed principal series. The local center maps into the power center, so
  the characters agree. The principal series isomorphism for equal central
  characters transports the expansion to the prescribed model.
* `tame_swap` chooses a local splitting compatible with the topology and compares
  its topology with that of the normalized integral splitting using openness of
  the power map at one. The torus pairing and maximal commutativity of the tame
  inducing subgroup give the hypotheses of
  `eq_smul_of_fixed_normalizedIntegral_of_topology_eq`. The integral splitting
  has image the transported lifted level. Hence `Expansion.swap` applies to two
  sections fixed by that level.

`starModel` evaluates the transformed section on families with the chosen
coordinates inserted by `slots`. Surjectivity gives separation. Each local
expansion provides replacements and the submodule span condition after transport
back by the inverse equivalence. `starModel_action` converts translation in one
variable to right translation on the original space when this translation
preserves membership.
