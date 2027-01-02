# Applying the scalar relation on a chosen splitting

`CalibratedOrderedApplicationStatement` is a conditional application of the reduction of AGIKMS, Corollary 6.5.2 and §7, to the scalar part of Theorem 1.10.5(2). It gives the distinguished action at all keys in range and the scalar relation of the original local system for every co-tempered parameter on the top group. It makes no distributional assertion.

The first inputs are those of `RegularOrderedApplicationStatement` through the choice of reflection operators. They include the ordered Aubert, matching and orbital results, the component boundary assumptions, packet pairings and determinant data, the common field with its tensor and twist catalogues, the Aubert family and spectral comparison, and the ordered row models. Two more inputs refer to the system bounded by the top degree.

* For each chart family using the reflections, choose a single selection and family of lines on which `CalibratedMerges` and `CalibratedCuts` both hold. These are the orbit and line tests in `ArthurSelectedOrbits`.
* Given `StarComponentInputs`, at every non-tempered top key in range and every one-block presentation, choose a count and a splitting of the concrete induction. Supply either `StarDirectModels` and `StarOneDiagram` at that count, or the two local topology instances and `ComponentIntegralRows` on that very splitting. The latter relates the separate integral models to the prescribed inclusion of each selected summand.

The pairing restriction on the chosen count follows from compatibility and multiplicity freedom. The component branch uses the construction of `ComponentOneDiagram` from integral rows. The statement still requires the geometric comparisons and the diagram data, including the scalar evidence specified in those rows.
