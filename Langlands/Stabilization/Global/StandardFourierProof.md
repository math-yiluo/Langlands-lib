# Inverting a block of standard traces

`standardFourier` proves `StandardFourierStatement`, the finite cover
form of Arthur, *The endoscopic classification of representations*,
§3.5, pp. 154–156, (3.5.3)–(3.5.6). The hypothesis
`RGroup.TraceStatement` of the statement is the only input about
operator traces.

First evaluate the virtual character in the free vector space on the
labels, assigning each label the trace of its standard action. To
apply `RGroup.TraceStatement`, enumerate the finite label type by
`Fin`, transporting the resolution and compatibility along this
bijection. After expanding the finite sum, the inverse enumeration
returns each original label. This yields the value of `atLift` as
the evaluation of `RGroup.virtual`, and expanding its singletons gives
the first formula.

The chosen representative of an essential lift is essential. By
`RGroup.essential_iff` applied to the identity labelling, essentiality
is equivalent to nonvanishing of the virtual character. If $r$ is
conjugate to $u\,\mathrm{pick}(r)$ with $u\in Z$, conjugacy invariance
(`RGroup.conjugate`) and the translation formula (`RGroup.translate`)
show that the virtual character of $r$ is $\chi(u)^{-1}$ times that of
$\mathrm{pick}(r)$. Hence the virtual character of $\mathrm{pick}(r)$
is nonzero, and $\mathrm{pick}(r)$ is essential.

Apply the same evaluation to `RGroup.inversion`. Inessential elements
drop out by `RGroup.inessential`. In the product of the character with
the virtual character, translation by $u\in Z$ contributes $\chi(u)$
and $\chi(u)^{-1}$, respectively. These factors cancel, and both
factors are invariant under conjugation. Replace each remaining term by
the one for its chosen representative and distribute the inverse group
order through the sum. This proves the inverse formula with the
original lift indices.

At the identity the character equals the dimension of the irreducible
representation. The index `RGroup.firstCopy` witnesses positive
dimension. The identity lift belongs to the central subgroup, so the
normalization of `pick` applies to `first`.
