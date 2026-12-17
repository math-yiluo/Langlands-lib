# Extension of the comparison as a group homomorphism

`sectionStabilizerExtension` proves `SectionStabilizerExtensionStatement`.
It isolates the extension step in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Lemma 2.1.1, p. 30. The codimension bound here is at
least two on the action space \(Z\).

`bijective_baseChange_of_codim_two` applies `flatHartogs` to the underlying
affine schemes of two affine groups \(H,K\) over an affine base \(S\).
Flatness of \(H\) gives a unique extension of the underlying morphism.
Since it is a homomorphism over the schematically dense open,
`isMonHom_of_schematicBaseChange` gives the homomorphism identities
everywhere. The sources of the unit and multiplication identities,
\(S\) and \(H\times_S H\), are flat over \(S\), and \(K\) is separated
by affineness. This works even when \(K\) fails to be flat.

For the application take \(S=Z\), \(K=I\), the universal stabilizer,
and \(H=\chi^*J\) with \(J=\epsilon^*I\). The stabilizer is a closed
subgroup of the pullback of \(G\), hence affine over \(Z\). Its pullbacks
to the section and back to \(Z\) remain affine over their respective bases.
`sectionStabilizerComparison` gives smoothness of the section group
and a unique comparison isomorphism on the open \(U\). Consequently
\(\chi^*J\) is flat over \(Z\).

Compose the canonical identification of iterated pullbacks with the
comparison over \(U\) and extend the composite by the bijection above.
The uniqueness of the comparison identifies any two restrictions,
so injectivity gives uniqueness over \(Z\).
`IsSectionExtension.isIso` records that the restriction is invertible.
