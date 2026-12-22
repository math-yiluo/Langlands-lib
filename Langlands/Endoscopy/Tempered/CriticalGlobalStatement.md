# Global comparisons at the places of a restricted row

`CriticalGlobalStatement` reduces `CriticalDomain.Sources` to `CriticalDomain.Production` by constructing the simultaneous products. The reduction is for a fixed local system and all matched rows of a given degree. It takes the component and two-place results displayed in the Lean statement as inputs.

## What must be supplied

For each assembled row \(E\) with the required finite and spectral tests, `Production` may use `CriticalDegree` and the strictly smaller inputs `Lower`. It must then give `GlobalData` and `Produces`. The field is `E.setting.K` in universe zero, and the distinguished finite place is `E.places.u₀`. The group scheme, Hecke space, symmetries, split product, identifications of place groups and admissibility of the source tensors are explicit. An enumeration \(\tau\) relates the archimedean indices of the simultaneous family to the infinite places of this field. The selected archimedean factor has index `j`.

The parameter image has a determinant map for the signs of \(E\). The data include its finite abelian component presentation, adjoint basis and root numbers. For Arthur one needs genericity, and in the regular case also finite scalars and the rotation data. Matching a particular global construction to all these objects is part of the hypothesis.

For each compatible determinant map on the raw signs and component bijection, `Produces` asks for local operator and endoscopic distributions in `PurePlaces.LocalForms`. It also asks for the applicable comparison pair on forms with those distributions, the given geometric data, identities, two-place separation and complementary products. The comparison constructors are required on the very terms of those forms.

* `ArthurAt` uses the elliptic pair with the actual doubled and total counts, either side of the coupled pair for a singleton, and the exceptional pair for the remaining two patterns.
* `MokAt` uses the corresponding comparison for every admissible enumeration. An equality in `LabelledTerms` identifies the terms and the component isomorphism together. In case (2) the first position is omitted, even in the singleton companion.

This is a conditional reduction. It leaves the global parameter and local distributions, their matches, and the earlier comparison constructors as inputs. No summed comparison on the simultaneous test is required. The conclusion supplies the pair and product hypotheses of `CriticalStepStatement`, with both term universes and the two global place-test universes specialized to zero.

## Mathematical origin

The separation of two places and the transport through the determinant labels combine `PureTwoPlaceStatement` and `CriticalFormsStatement`. The case distinction and ordered products use the following sources.

* J. Arthur, *The Endoscopic Classification of Representations*, (4.5.11), (4.5.16) and §6.4, pp. 330–332, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, (5.7.23), (6.2.2), (6.2.10), (6.4.21)–(6.4.22) and §7.4, pp. 201–204, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
