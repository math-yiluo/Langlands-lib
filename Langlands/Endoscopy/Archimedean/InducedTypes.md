# Compact support bounds from lowest types of normalized induction

`CompactTransfer.InducedTypesStatement` treats the inducing labels in
the compact type comparison of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, IV.3.4 (1)–(2), p. 461. It isolates
the lowest type argument used in Delorme–Mezo, *A twisted invariant
Paley–Wiener theorem for real reductive groups*, §7, Theorem 3 and
Proposition 4, pp. 365–367.

Use smooth compactly supported functions in twisted charts on a linear
real reductive group. Fix a chart, a left invariant Borel measure and
a twisting character. Each label of a linear transform `D` is assigned
an `InducingBlock`, consisting of a parabolic pair and a nonzero
Hilbert representation of its zero Levi subgroup. Its `model` at
\(\nu\) is the restriction of normalized parabolic induction at
this complex exponent to the maximal compact \(K\).

The hypotheses are as follows.

* `TypeLength` is a real-valued function on compact types, invariant
  under equivalence, with finitely many classes below each bound.
  The types of least length occurring at exponent zero must separate
  the labels. Thus two blocks having even one such type in common have
  the same label.
* Each coordinate of `D` lies in the span of twisted traces `IsTraceOf`
  whose ordinary compact actions before height twisting embed in the
  induced model of its label. The inducing exponent may vary among
  the generators.

Every fixed compact type then occurs in only finitely many labels,
even allowing arbitrary exponents. A finite bound on the left types of
a test gives a finite bound on its inducing support, uniform in the test.

For the last conclusion assume `TypeLength.SingleBlock`. For each
label one can match all the coordinates of any test at that label by
a test with lowest left types and with right types of length bounded
in terms of the label alone. This is the lifting input suggested by
the sum of paired types in Delorme–Mezo, Proposition 4. The conclusion
provides a partial order on the labels and `Interpolation` for that
order, including finite lower intervals and finite sets of matrix
representatives for both sides of each lift.

The statement takes the length, separation, trace expansion and the
single-block lifting property as inputs. It does not identify the
inducing labels with elliptic spectral types or assume that normalized
induction is irreducible.
