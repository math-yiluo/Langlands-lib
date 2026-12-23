# Ambient centralizers of the common family of twists

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§4.3–4.4
and §5.4, pp. 153–155, the connected centralizer is fixed once the
torsion part is fixed. The rational representatives of the Lie class
vary inside it. `CommonTwists.Attached` records this separation in the
presence of a compatible ambient chart. At a given twist,
`exists_attached` uses the class of the identity transporter in the
smaller Lie orbit to obtain one integral row. Applying `AmbientTwist`
to this row gives a centralizer point and simultaneous models. The
origin formula depends only on the twist.

`large` composes the pinned identification with the corrected
isomorphism and the inclusion of the neutral Levi centralizer. `small`
restricts it along the standard face. `large_factor` and `small_factor`
identify their rational maps to the original group by the two commuting
squares. Consequently the refined subgroup lies in the neutral subgroup
used in the component count, which in turn lies in the image of the
ambient centralizer. `inclusions` allows both inclusions to be strict.

For every class at this twist, `delta` and `unip` pull back the matching
point and its unipotent factor along the same chart. Equivariance on
both sides and continuity of the inverse group isomorphism give the
Jordan decomposition with the common torsion point. Under
`HasExponentialDecomposition`, `logarithm` then gives existence and
uniqueness of its logarithm in the connected centralizer. Identifying
that logarithm with a particular transported Lie vector requires a
further comparison of exponentials.
