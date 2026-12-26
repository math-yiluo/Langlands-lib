# Detecting the defect on individual Levi data

This criterion combines the local defect formula of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.4.4,
pp. 975–978, with the individual integrals and descent of vol. 1,
II.1.12 and II.1.15. It describes the kernel of the local map for a
fixed comparison and a fixed admissible test class.

Let $T_i d$ be ordinary distribution transfer from one of the Levi data
of `ComparisonInputs`, implemented as `singleTransfer`. Put
$$
 D_i(d,f)=I^{\widetilde G,\mathcal E}_{\widetilde M}(i,d,f)
             - I^{\widetilde G}_{\widetilde M}(T_i d,f).
$$
The first term of `individualDefect` is the individual weighted sum
over ambient parameters with the prescribed stable rows and measures.
The distribution $d$ lies in the stable geometric subspace.

## Inputs

`GeometricRows` uses the stable class parameter of the Levi for both
compact terms in the [link](TwistedLinks.md).

* At each ordinary level the uncorrected integral is
  [`Geometry.raw`](TwistedRows.md), hence `ParabolicHeights.semisimpleJ`.
  `Normalized` specifies [aligned parabolics](TwistedNormalization.md)
  with unit volume factor. The ambient parameter map pulls compact
  sets back to compact sets and factors the label on the regular locus.
* The labels agree on the [regular norm loci](TwistedParameters.md).
  The compact individual forms use
  [recursive auxiliary rows](TwistedStableBound.md), with each uncorrected
  row in the span of upper point limits over the closure of the carrying
  set as specified by `AuxiliaryStage.PointInput`. These compact rows are distinct
  inputs from the stable rows in the definition of $D_i$.

As in [the patching theorem](TwistedPatching.md), the two local induction
hypotheses and paired germ expansions at each Levi centre are required.
The comparison includes geometric surjectivity and descent of the
weighted sum. The criterion assumes these data and the link identities.

## Criterion

For $d$ supported over a label $y$, `TwistedDefectStatement` asserts
$$
 (T_i d)\bigl(\epsilon_{\widetilde M}(f)_{H(y)}\bigr)=D_i(d,f),
$$
where the subscript denotes the compact component at the height of
the fibre. For $f$ in the exceptional-test domain, each of the
following conditions is equivalent to $\epsilon_{\widetilde M}(f)=0$.

1. The descended endoscopic and ordinary invariant integrals agree on
   every geometric distribution of the Levi.
2. $D_i(d,f)=0$ for every datum in the family and every stable geometric
   $d$ on that datum.
3. The same individual equalities hold for inputs supported over one
   label of a common regular point.

The last test ranges over all common regular points. It permits arbitrary
geometric distributions over the selected label. Whether these equivalent
conditions hold for every admissible test is a further stabilization question.
