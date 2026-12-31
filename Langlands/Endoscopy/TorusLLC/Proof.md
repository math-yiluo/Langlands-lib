# The normalized local Langlands correspondence for tori

`Langlands.Endoscopy.TorusLLC.torusLLC` proves the five conjuncts of
[`TorusLLCStatement`](Statement.md) by applying `And.intro` four times.
The first two conjuncts fix the reciprocity conventions used in the last three.

* [`nonarchReciprocity`](NonarchReciprocity.md) proves
  `NonarchReciprocityStatement`. Each characteristic-zero nonarchimedean
  local field has a unique geometric reciprocity family, and every such
  family satisfies `IsWeilReciprocity`.
* [`archimedeanReciprocity`](ArchimedeanReciprocityProof.md) proves
  `ArchimedeanReciprocityStatement`, giving `IsWeilReciprocity` for both
  explicit families, `realReciprocity` and `complexReciprocity`.

In each case the maps \(W_E \to E^\times\) for finite subextensions are
continuous and surjective with kernel the closure of the commutator subgroup.

[`nonarchTorusLLC`](NonarchProof.md) proves `NonarchTorusLLCStatement`,
giving existence and uniqueness of a normalized correspondence for **every**
geometric reciprocity family. Using this theorem directly preserves the
quantifier over all families satisfying `IsGeometricReciprocity`.

For `realReciprocity`, [`realTorusLLC`](RealLLC.md) proves existence and
uniqueness as stated in `RealTorusLLCStatement`.
For `complexReciprocity`, [`complexTorusLLC`](ComplexProof.md) supplies
`ComplexTorusLLCStatement`. In all three cases uniqueness concerns the
whole natural family of maps for tori, with the normalization on induced
tori specified in [Basic](Basic.md).
