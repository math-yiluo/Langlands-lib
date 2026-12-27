# The regular comparison with at least two blocks

`CriticalRegularStatement` specializes the comparison to a realized regular row with at least two constituents. It obtains the `Produces` implication used in `CriticalGlobalStatement` at a tested archimedean index. The conclusion uses the two distributions on the given Hecke space and the given identification of the determinant coordinates.

## Input and order of choices

`CriticalFamilyLemmas` collects earlier implications for the place test, geometric realization, weights, Hecke traces, cofinal comparison rows, local expansions and family identities. The statement also uses `CriticalSpectralStatement` and `CriticalLabelsStatement`. Fix the product, sign and sigma results, an assembled row with its degree calculation, and a realization on a simple datum with its `SimpleTwist` coefficient data. The parameter is `E.linear assembled deg`. Its Hecke coordinates determine every fibre, spectral bound and covering hypothesis.

Assume resolutions, a finite cover of the nonempty simple fibres, admissibility, symmetric transfer, lifting at the distinguished member, spectral bounds, trivial target central subgroups and the individual discrete covers. In the unitary case the outer group at the distinguished datum is subsingleton and each retained datum has weight one half.

A selection `T`, surjectivity of the member map and a tested index `j` are obtained before the local distributions are chosen. For `j` and, in the unitary case, every index over the testing set, one has the kernel test and the splitting at the corresponding place. For each such `j'`, put `D₀ = T.data σ.2.1 j'`.

## Conditional production

For each determinant homomorphism and compatible component bijection, the remaining premise asks for local forms `R`. For every system `X` of component forms and joint complement `C` with the prescribed barred group, adjoint data, roots, identities, separation and products, it requires the following inputs.

* One family of predictions satisfies `Balanced`, `ClassicalComparison` and `Away` outside the selected datum. These are the twisted balance, the ordinary comparison at the selected group, and the predictions at the other data.
* A critical place uses `R.operatorForms` and `R.endoscopicForms` with that same `C`. The two local equations hold against its packet. The packet has the required spectrum and relative labels, and the localization has the kernel coordinates.
* The member at this place has the inducing data. For some model of the simple fibres the expansion has `FamilyTraces.FactorPlaces`, the localization and individual factor conditions on arbitrarily large finite sets of places.

Then `D₀.Produces` holds with the same index universe for the spectral pieces and their groupings. In particular the Arthur pair has the actual number of doubles and total number of constituents. For Mok the conclusion holds for **every** ordering and label isomorphism allowed by `D₀.MokAt`. The conclusion supplies neither a globalization nor the comparison, local packet and factor hypotheses above. The singleton and exceptional regimes lie outside this implication.

## Mathematical origin

This is a derived combination of the regular critical cases, their place condition and the trace comparison. The explicit dependence on `R`, `X` and the coordinates comes from the simultaneous test formulation in `CriticalGlobalStatement`.

* J. Arthur, *The Endoscopic Classification of Representations*, §5.2, pp. 264 and 267, Assumption 5.4.1(c), p. 285, Lemmas 5.4.3–4, pp. 290–293 and §6.4, pp. 330–332, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, §6.2, pp. 161–163, Assumption 6.4.1(c), p. 178, pp. 183–185 and §7.4, pp. 201–204, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
