# Regular-to-singular passage on a sum of distribution spaces

`GermCentrePassageStatement` combines the logarithmic comparisons of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.7.4(ii) and III.7.6(ii), pp. 401–406, with the diagonal recovery
in Arthur, *A stable trace formula III*, §3, pp. 30–38, (3.4) and (3.7).
The combination follows from linearity at a **fixed ambient test**. A
single distribution can involve both kinds of expansion, and the choice
of summands may change with the test.

Fix a local triplet and a source Levi over a nonarchimedean local field
of characteristic zero. Use the measured orbital quotients. Assume the
relevant local induction hypotheses for the weighted integrals and germs
and the regular identity on the whole indicated regular space.

## Comparison

For each test class \(f\), `comparisonExpansionSpan` is the sum of

* the regular space `regularGeom L`,
* if `C.expands` holds, the equisingular space and the span of inputs
  with central pairs for the comparison domain and a choice of descent
  laws, and
* the geometric spaces over all germ centres satisfying
  `RegularTopAgreement` at \(f\).

The last condition asks for one paired expansion with eventual scalar
agreement of its two top terms on the strongly regular rows near the
centre. A common top term suffices. The charts and terms may depend on
\(f\). The expansion itself still has the full meaning of
`PairedGermExpansion`.

The weighted defect at \(f\) vanishes on this sum. For each indexed Levi
datum and every stable geometric input whose transfer belongs to the
sum, the invariant integral on the transfer equals the individual
endoscopic integral at \(f\). This includes the subtraction denoted by
`properDatumIntegral` for a nonidentity datum. If the sum contains the
whole geometric space for each test, measured agreement holds on that
space.

## Stability

Assume regular stability for every system. For system \(Z\) and \(f\)
in the ambient stable kernel, `stableExpansionSpan` is the sum of

* the stable part of the regular space,
* if `S.Equisingular Z` holds, the stable spaces over stable equisingular
  classes and the span of stable inputs with a `StableDevelopment` and
  stability of the constant term for the same descent laws, and
* the stable spaces over all centres satisfying `RegularTopVanishing`.
  Here one expansion suffices whose top term on nearby regular stable
  rows annihilates \(f\) eventually.

The integral for \(Z\) annihilates \(f\) on this sum. Containment of
the stable geometric space in each such sum implies measured stability
for all systems.

The argument works for the local triplet formalism, hence also for the
ordinary twist. Regular comparison, regular stability and the indicated
coverage conditions remain inputs for the full conclusions. The statement
does not construct the expansions, establish their coverage for a given
group, or address archimedean places.
