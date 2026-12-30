# Proof of geometric induction at a finite place

`Langlands.Stabilization.Local.PadicInduction.padicInduction` proves
[`Statement`](PadicInduction.md) for the comparison rows selected by `P`.
It separates the passage to singular support from the induction on Levi
spaces. The latter uses `SingularPassage P` as a hypothesis, so the first
part gives one way to supply that hypothesis.

## Passage to singular support

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.7, p. 1237, recall the passage from the strongly regular
identity to the full geometric identity. For a selected comparison `C`
with the local induction hypotheses, `Developments P laws` supplies the
equisingular expansion `C.expands` and a choice of stable semisimple fibres
with `FibreDevelopments`. For each nonzero individual transfer from such
a fibre, the latter gives the two central expansions with common
intermediate coefficients and agreement of the nonmaximal ambient
coefficients. The proof applies the implication in `TransferFibresLaws`
corresponding to vol. 1, III.7.4(ii), pp. 401–405. With the induction
hypotheses and `EndoscopicWeightedIdentityRegular C`, these inputs give
`EndoscopicWeightedIdentity C` on all of `sourceGeom`.

## Restriction of the geometric hypotheses

For a distribution `T` on the Levi `M`, `supports` proves the implications

\[
 T \in \texttt{regularGeom}\ L
 \;\Longrightarrow\; \texttt{RegularInput}\ M\ T
 \;\Longrightarrow\; T \in \texttt{sourceGeom}\ M.
\]

For the first, project the finite set of representatives strongly regular
in both spaces to rational points of the Levi. Each Levi model supplies
a semisimple model with toral neutral centralizer. The projected set is
finite and `onSet_mono` carries the support condition to the union of its
rational orbits. For the second implication the same finite set in
`RegularInput` witnesses finite orbit support after forgetting regularity.

`restrictRow` uses `SourceStabilityLaws` to express measured agreement as
equality of the two rows in fixed Haar coordinates. It applies the second
implication and evaluates at each test. Applying this argument to `Proper`
and `Fixed` restricts the two local geometric hypotheses of X.7.1, p. 1225,
to their regular versions in X.3.5, p. 1164. In turn `restrictStrong` uses
the first implication, linear map extensionality and the reverse direction
of the coordinate criterion to obtain measured agreement on `regularGeom L`.

## Descending induction by inclusion

Write \(S_D\) for the image of the twisted chart of a Levi `D` in the
ambient space. `finiteAbove` bounds the images containing \(S_L\) by a
finite set. Besides \(S_L\) and the whole space, `ChartsAbove L` realizes
each such image by an intermediate Levi. `InvariantInputs.complete` finds
that image among the finitely indexed Levis of the compact recursion.

In an upward closed family of these images, `descend` considers images
for which **some** chart fails full comparison. If any exist, choose a
maximal such image and a failing chart `A` over it. Every chart with
strictly larger image satisfies full comparison, since a failure there
would contradict maximality. This gives `Fixed (ComparisonAssertion P) t A`
without identifying different charts with the same image. Together with
`Earlier (ComparisonAssertion P) t` it gives the local induction hypotheses.
The regular step at `A` followed by `SingularPassage P` now contradicts
failure at `A`.

The two applications differ in the images considered and the step used.

* For \(S_L \subsetneq S_D\), the regular fixed-Levi hypothesis already
  gives regular comparison at `D`. Apply `restrictStrong` to get the step.
  This upgrades `Fixed` to full comparison on all strict enlargements.
* For \(S_L \subseteq S_D\), restrict the assumed full proper comparison
  and the full comparisons above \(S_D\) to regular inputs. `RegularSteps`
  supplies the strongly regular identity on all tests as in X.3.5, p. 1165.
  This gives full comparison also at the initial image.

Both applications include the ambient image whenever it meets the stated
inclusion. At that image the hypothesis on strict enlargements is vacuous.
