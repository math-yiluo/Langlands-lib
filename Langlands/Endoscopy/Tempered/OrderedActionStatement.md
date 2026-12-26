# The ordinary generic action from ordered Levi transfer

`OrderedActionStatement` is a conditional specialization of the scalar premise immediately before Theorem D.2.1 of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, pp. 181–182. It combines the defining character comparison in §1.10, pp. 29–30, the method of Lemma 6.3.1, pp. 106–107, and the ordinary Whittaker equation of Theorem 1.8.1(1), p. 27. The extension, the product Whittaker character and the induced map must all use the same representatives.

## Ordered inducing data

Fix a table place and its word. The assumptions of `OrderedSignedSourceStatement` specify the proper presentation, tempered ambient parameter, presentation of the residual key, common field, reflections, Levi factors and ordered cuts. For tempered keys at the residual index, the packet data and ECR2 are required only for keys strictly smaller than the ambient one. For the split even group of rank zero one needs the trivial point group and a nonempty packet. Elsewhere one uses `ResidualSelection` and a dimension bound of one for the Whittaker forms of every irreducible embedded in a restriction. These two inputs are among the conclusions of `CalibratedResidualStatement`, which uses lower ECR1 and ECR2 with principal and split calibration. An exterior residual sign also requires the twisted detector.

The hypotheses retain the signed lift action, tempered GL coordinates in strictly smaller dimension, realizations of the unpaired operators with Arthur data over the common field, ordered image and lifting, residual geometry, and the orbital comparisons for Whittaker-normalized block twists. They include no scalar for the paired self-map. There is no restriction to one block, distinct blocks or words with trivial permutation.

The result supplies an ordered parabolic and a signed source with the same descent, product ECR on the residual packet and simultaneous matching for every Weyl element and residual component. The residual and GL characters agree with the prescribed ones as dependent pairs. The connected dimension bound holds for this source. On every inducing class the shifted equivalence for the chosen word fixes every form for the product character. Here the GL datum is the direct product on the given block subgroups and the residual shift is `OrderedSwap.shift` for the specified reflections.

## Ordinary Jacquet comparisons

`TablePlace.OrdinaryCharts` uses these explicit input characters and shift. It offers two geometric cases.

* On a full open cell, assume heredity geometry, smoothness and `PinnedCell` for each class admitting a nonzero inducing form. This comparison has a common cell with continuation data for every nonzero form. In particular it allows the two forms on one orthogonal occurrence discussed in Lemma 2.1.1(b), p. 34.
* At the split even endpoint one may instead take a parabolic inside the identity component, connected heredity geometry and smoothness, and a covering by that component and a character-preserving involution times that component. Use `RegularLine` for every nonzero inducing form, with the long representative in the identity component.

In both cases the lift is the product of the represented residual shift and the chosen Weyl lift. The chart must realize the actual normalized operator at zero, with root order determined by the permutation supplied to `rootWord`. These analytic and geometric inputs are hypotheses. They are needed to deduce the ordinary equation or the common-cell equation.

## Generic summands and restriction

`TablePlace.GenericActions` states invariance of all ambient Whittaker forms and `FixesGeneric` for every indicated family of splittings, allowing repeated inducing classes. Thus the self-map is the identity on each generic summand, in particular on the unique one when uniqueness is available. The conclusion also applies to every `FiniteLocal.Selection` of connected operators and every identification of the connected Whittaker subgroup with the given subgroup that preserves the elements and characters. This is the action assertion for the selected inductions. Selection and existence of the generic member are separate inputs in a packet application.

For even orthogonal groups, Remark D.2.2 on p. 182 takes both the test and the normalizer datum for the identity component. The sums over the fixed inducing classes and the target packet are divided by the respective component indices. The present result concerns operators before taking those weighted sums. It does not establish the distribution comparison or the exceptional exterior Jacquet equation.
