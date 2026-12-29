# Pointed families of pure inner forms

`PureFamily.Representatives` records a choice of simply connected
cocycles with one representative for each projected cohomology class.
The projection is to the ambient reductive group. The value at the
distinguished index is the constant cocycle with value one.

For a finite index set, `Representatives.family` turns a collection of
compatible [pure charts](../../../Endoscopy/MW/PureFrame.md) for those
representatives into a K-family. The relative comparisons and cochains
give the [pure frame](../../../Endoscopy/MW/PureFrameProof.md).
The enumeration assumption gives the K-condition at every component.
The set of frames consists of the entire equivalence class of this
frame. The identity cochain witnesses reflexivity, and
[`isK_of_equivalent`](CentralQuotientFamily.md) propagates the
K-condition to each member of the class.

`Representatives.exists_family` applies when the original covering map
is invertible and the composite projection exhibits the derived subgroup.
The [chart construction](PureFamilyChart.md) supplies every chart away
from the distinguished index. At that index the identity chart retains
the specified component itself, as in the neutral case of the
[real construction](../../../Endoscopy/MW/RealFamilyProof.md).
Every covering map in the resulting family is invertible. Finiteness
and the choice of the cohomology representatives are hypotheses here.
