# The block sum of a contributing constituent

`HeckeSpectralLabelsStatement` specializes spectral stabilization to the ambient parameter comparison using GL input on families of spherical classes. The setting is Arthur, *The endoscopic classification of representations*, §§1.3–1.4, pp. 20–28, §§3.2–3.3, pp. 134–144, especially (3.3.11)–(3.3.15), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §§4.2–4.3, pp. 92–98, including (4.3.5)–(4.3.6). For Mok use the ambient group over the quadratic extension, both places over a split place, and conjugate duality. The argument is a consequence of the spectral comparison at pairs in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.8.1 (2), p. 1241, with the semi-finite expansion of X.5.3, pp. 1207–1208.

## Which GL inputs suffice

`Labels.fits` asks for a degree-correct isobaric block description almost everywhere for each automorphic triplet family realizing a pair with nonzero **coefficient vector**. `Labels.unique` is uniqueness of the automorphic family at a given level in a fibre over a parameter. There are two sufficient criteria.

* `Labels.of_image` takes that uniqueness and coverage by parameter classes just for the indicated pairs. A matching parameter supplies a block sum by its unramified formula. This allows use of the GL classification on the spectral subset.
* `Labels.of_levels` instead takes the stronger isobaric description of every automorphic triplet family at every place outside its level, rigidity, and the standard coordinate cycles at all good places. These imply both conditions by `HeckeFrobeniusBlocks.OnLevels.equal` and restriction of the local polynomial description to almost all places.

`Data` adds realization by automorphic forms on the active spectrum, rigidity, standard cycles almost everywhere, the local formula for the twist and the archimedean comparison of weights and sizes. The origins of the last three conditions are described in `HeckeFrobeniusBlocks` and `HeckeSupported`. These are explicit inputs. Neither criterion requires the automorphic occurrence of every formal parameter.

## Independence of level

For one constituent and nested exceptional sets $V\subset W$, choose a nonzero vector fixed outside $V$. It is fixed outside $W$ too. At a place outside $W$ the same local double-coset sum acts on that vector by both local scalars, which proves `local_eq`. For unrelated sets compare both with the spherical character at their union. Separation by the local Hecke characters gives equality of the Satake classes on the entire common good set in `overlap`, hence equality of global classes in `class_eq`.

For a constituent of nonzero coefficient, any realized spherical label gives a nonzero coordinate of the pair vector. The pair identity and the alignment give the twist test. `HeckeVectorOccurrence.automorphic` gives automorphy from the realization by forms. These arguments remain valid when the traces of that pair cancel. Apply `Labels.fits` once and transport the resulting sum using `class_eq` and `Fits.congr`. This proves the constituent condition `HeckeSpectralImage.Isobaric`. In the auxiliary implication a constituent without any realized label imposes no restriction on that sum. In the full comparison `HeckeParameterSlice.Result.parameter` gives existence as well as uniqueness for every nonzero coefficient.

## One comparison

The stabilization input is `ComparisonData` of `HeckeFromMW` and an MW formula with its induction and separation hypotheses. The descent input `Descent.TripletDescentStatement` is the triplet identity of the Stabilization descent theory, MW VI.6.5. The theorem `Spectral.Theorem.spectralStabilization` and the five realization laws in `HeckeSpectralLabels.laws` are applied to that formula and the same discrete spectrum. The conclusion includes the radius comparison, transfer and normalization assertions of `ComparisonData.Conclusion`.

For each such comparison, `Data.parameters` supplies the GL data to `ComparisonData.at_parameters`. `Result` uses a single expansion for `AtParameters`, the fixed-level formula `Single` and `HeckeParameterSlice.Result`. In particular the ambient form on all tests is the trace with coefficients restricted to the specified parameter. The balance and simple-site assertions have exactly the additional hypotheses in `AtParameters.simple`, with induction below the given degree for the assertion off the image. No same-degree packet or multiplicity formula is assumed.
