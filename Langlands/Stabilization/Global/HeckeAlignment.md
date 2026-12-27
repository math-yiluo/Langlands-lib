# From individual ordinary transfers to the recursive comparison

Arthur, *The Endoscopic Classification of Representations*, §3.2, pp. 134–135, (3.2.3), uses the stable distribution on each auxiliary group. Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.7 (1) and X.5.8, pp. 1215–1217, describe transfer and stable subtraction in spectral coordinates. `HeckeAlignmentStatement` connects the two recursions under hypotheses on the individual groups and the maps between consecutive groups.

## Ordinary charts and links

A link in `DiscreteInduction.Diagram` requires quasisplitness of the auxiliary group at `setup.aux.index`. `Link.target_quasi` uses that component as the witness after transport along `levels.group`. The source restriction uses the component tuple. The target restriction uses `Coordinates.Target.Fits.adelic` for the designated summand and extends by zero on the other components. In `D.Inputs` a Hecke match must realize these restrictions on the two component extensions. Quasisplitness of any other target component is unnecessary.

`ChartFamily` assigns an `OrdinaryChart` to every quasisplit site of the ordinary diagram. The chart fixes the spectrum, coefficients, norms, stability and proper endoscopic family with their finiteness, transfer and size hypotheses. Its map `read` assigns a Hecke test to each adelic test. The `HeckeComponent.Dictionary` hypothesis on this pair at each nonnegative radius includes the projected lift, the identification of contributing indices and character values, and invisibility of unmatched terms. The chart also specifies a weight-preserving injection of the endoscopic indices into the ordinary proper classes. At all sufficiently large levels its image on the active indices must be exactly the active ordinary list.

`Reads y E` says that **one** test gives both \(y\) under `read` and the evaluation \(E\) in the sense of `HeckeRegroup.Evaluation`. Equality of evaluations includes the spectral data, stable coefficients and test. This identification is stronger than an equality of scalar traces.

`Linked` compares only a group and each immediate successor. For each datum it asks for a linear map on the target orbital quotient. Applied to the transferred class of an ambient test it gives the ordinary transfer rows of its Hecke test. Applied to the stable class of any source test it gives the stable rows of a Hecke test at the successor, which must read the source evaluation. These character, index and orbital identifications are inputs.

## Constructing the recursion

`levels_for` puts the adelic test and its Hecke test at a common level where the active lists agree. It uses eventual omission of units and exhaustion of the Hecke module. `exists_matching` uses spectral transfer at this level on each active index. The transfer class in the orbital quotient is the stable class of a matching test.

`classes` restricts the injection to a bijection on the active lists. In `Linked.children` the quotient equations give ordinary matches, and the induction hypothesis gives alignment for the corresponding evaluations. Reindexing by the bijection and putting zero on inactive ordinary classes supplies a simultaneous ordinary test family. `Linked.aligned` now builds `HeckeDiagram.Aligned` by induction on the rank of the ordinary diagram. Each proper link decreases rank, and its target is quasisplit. The child can choose a new level for its own comparison.

With `D.Inputs`, `Linked.stable` applies the ordinary sum comparison and the spectral decomposition of stable subtraction. `StableValues` identifies each residual at \(t\ge 0\) with the corresponding piece of the stable coefficients, identifies their full trace with the stable distribution, and gives `HasSum` over the nonnegative radii.

## Application to a twisted ambient group

`Twisted.SourceChart` uses the original matching rows and the first ordinary chart at a source of the twisted family. For a given ambient test, choose a matching representative by the transfer theorem. Its class is the image of that test both under the original rows and under any `Valid` rescaling, by `HeckeNormalization.class_of_match`. Thus `orbitalCharts_of_linked` gives `OrbitalCharts` whenever the rescaling is trivial outside the indicated finite places. The assertion about rescaled rows quantifies over valid changes. Existence of a valid Whittaker change uses the separate product and normalization results.

For any given match on the twisted side, the original quotient equations and `Linked.aligned` give an ordinary match with the source evaluation. With `D.Inputs`, the residuals of that match agree at every nonnegative radius with the corresponding source pieces and sum to the trace of its stable coefficients. The comparison concerns the specified charts and does not construct their representation or orbital data.
