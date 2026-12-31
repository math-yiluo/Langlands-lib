# Parameter data and the discrete summand at a critical row

`CriticalParametersStatement` gives two inputs to the comparison at the same assembled `CriticalRow`. The first is `HeckeDiagram.Twisted.ComparisonData.ParameterData`, used in `CriticalMWStatement`. The second concerns the main action of `levi U.chart U.model U.reference` on the exact joint displays appearing in `CriticalTrace.atTwist`.

Fix a row with the assembly and degree conditions, a Hecke parameter \(D\) over the field of the setting, a twisted diagram with comparison data \(U\) and an automorphic model. Assume the following.

* `UnitaryLabels D` gives the individual unitary central character classes and their unshifted Frobenius polynomials. `CuspidalEulerConstituentRecoveryAt` is required over the field of the cuspidal labels.
* `HeckeFormImage.Inputs` supplies automorphic projections, a common identification of infinitesimal characters and the size formula. For each coefficient which is nonzero, one eigenform survives in the projection, with a fitting formal sum and its highest-weight compatibility.
* `HeckeFrobeniusBlocks.Cycles` and `HeckeDualBlocks.Chart` are given at almost every good finite place. These specify the cycles of the standard coordinates and the inverse-transpose comparison for the corrected twist and the cuspidal labels.

These inputs imply `ParameterData` before imposing any additional assumptions for the main term. Assume in addition `GeneralLinearCuspidalDatumGramClassStatement` and `StandardCharts` for the normalized main action with the uniformizer values of a unitary Hecke character. The charts are given after writing the degree as a successor. At every level and every display one has `DiscreteBlocks`. The selected parts of the main action at the assembled class are empty and its main sum is zero for every radius and level test.

The reduction uses `CriticalUnitaryLabelsStatement`, `CriticalSatakeStatement` and `CriticalMainBlockStatement` together with the comparison of spherical labels on projections in `HeckeFormImage`. It leaves the ordinary and twisted regroupings, the construction of these input objects and the domain of the globalization separate.
