# Even orthogonal packet sums on the outer coset

`EvenOuterPacketStatement` formulates the representation side of the passage from Kaletha–Mezo, arXiv:2605.06922v1, (5.2.5) and (6.1.1), pp. 33–38, to Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1, pp. 195–197. The statement allows a surjective refinement of the abelian group `F.OEven hz` and keeps the connected occurrences of `PairedPacket` separate. An odd-dimensional occurrence makes the determinant quotient onto. A single identification of its kernel with `F.SOEven hz` is required to induce the given inclusion.

## Inputs to the comparison

`RefinedFibre` chooses one Hilbert representation of the disconnected group and one finite-dimensional complex representation of the refined group `D` at each index. Finite-dimensional label spaces are taken in the universe of the complex numbers, allowing all finite matrix models. `IsCorrespondence` expresses the following hypotheses on the uncorrected representatives over one connected occurrence.

* Each Hilbert representative is irreducible and unitary and its restriction contains an isometric copy of the connected representation.
* Each refined label is irreducible and contains the prescribed connected character on the preimage of the determinant kernel. All such irreducible labels occur, up to equivalence. Neither side repeats an equivalence class within this fibre.
* Twisting a label by a component character twists its Hilbert representative up to continuous equivalence. The label test uses equality of characters with the indicated twist, expressed using the contragredient at the inverse. This is the ordinary character in finite dimension.

The hypotheses model the part of (5.2.5) used in the comparison. They do not assume that the restrictions are irreducible or that a particular packet member is stable. They need no assertion about disconnected representations outside these fibres.

## The two sums

Write `a` for the image of `r⁻¹` in the component group of order two. `HasRefinedCosetSum` uses the stable occurrences only. A summand uses the dual trace at `r⁻¹` on the label and the operator at `a` on the paired representative. The character `ε` multiplies this operator by `ε(a)`, following the correction after Kaletha–Mezo Lemma 5.2.5 on p. 36. The labels are unchanged. The trivial character recovers the uncorrected expression.

`HasEvenExtensionSum` requires existence of a family of bounded extensions and evaluates the full sum for **every** such family. Each extension must correspond to the corrected representative by a continuous linear equivalence. Its `EvenLabel` restricts to the given connected pairing and agrees after inflation with the dual trace at the inverse for all elements of `D`. The character coefficient is evaluated at the image of `r`. The integrated traces use the same subgroup, measure and test in both formulas. There is no factor for integration over the other coset.

The statement asserts existence and uniqueness of the first sum and equality of the two predicates for each proposed value when the connected traces exist and `a` is nonidentity. The construction of the packet, the identification of `ε` for a given Whittaker datum, the matching of tests and the endoscopic character identity are separate inputs to the application.

## Lemmas proved here

`RefinedFibre.index` is conditional on `RefinedIrreducibleLabelStatement` and `RefinedComponentDescentStatement`. Choose the ordinary character extension given by irreducible label descent. Two indices mapping to the same extension have equivalent labels. Conversely the scalar representation of each inflated extension is irreducible and satisfies containment, so coverage and uniqueness give surjectivity. Compose this bijection with inflation and invert. The dual trace formula now turns the assumed equivariance into `MatchesUpToEquivalence`, giving a separated lift.

`twistedTrace_scale` evaluates the integration identity at a scalar multiple of the original vector, then applies the trace ideal and trace linearity lemmas. `HasRefinedCosetSum.twist` keeps the stable set and the chosen indices fixed and uses this scaling on every term. The remaining comparison is stated here as a proposition. Its intended reduction uses `EvenLabelsStatement`, `CorrectedPacketLiftStatement` and `OuterPacketSumStatement`.
