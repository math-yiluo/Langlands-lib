# A second local realization of the induced systems

The singleton comparison in Halleck-Dubé, *arXiv:2611.26750v1*,
§16.4, in particular Lemma 16.22, pp. 160–165, uses the original group,
the induced groups and groups appearing further in the stabilization
recursion. This module constructs local Lie blocks for these rows in
the case of a common action. The retained and additional fields may
differ. Each has an unramified quotient **onto** the same finite group
\(\Gamma\). The construction does not treat an additional place whose
decomposition group acts through a proper subgroup of \(\Gamma\).

`AuxiliaryPlace` keeps the ambient diagram and the particular induced
root data used by `LocalData.lowerModel` on the proper rows. It realizes
them over the additional field. `auxiliaryPlace_nonempty` proves existence
in common characteristic \(p\) prime to the ambient Weyl order and
\(|\Gamma|\), with `HasChamber`. The retained pinning supplies the Levi
directions. The top rows use `RootInduction.normalized_data` with
`localModelInputs` and `inducedCharacter`. For each lower row, the inverse
character isomorphism of its `InducedDatum` is a `LeviQuotientChart` by
the root and pairing identities. Its Weyl order divides the ambient Weyl
order by `LeviQuotientChart.weyl_card_dvd`. Thus `localModelInputs` also
provides a normalized family for this exact datum.

For a regular parameter at the additional place, `toAuxiliary` uses
`LocalLieFamily.leviBlock` with the induced character on the original
group and coefficient one on all the endoscopic rows. All directions
are expressed in the common Euclidean frame. This constructs the blocks
before stable subtraction. It makes no assertion of equality of their
values or of existence of a global parameter.
