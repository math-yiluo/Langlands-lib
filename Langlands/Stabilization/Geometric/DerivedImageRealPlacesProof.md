# Real detection on the derived image

`Langlands.Stabilization.Geometric.derivedImageRealPlaces` proves the
[real-place injectivity statement](DerivedImageRealPlacesStatement.md).
The local comparisons take place in the ambient group \(G\). To use them,
the proof compares the projected cocycles in an inner form of \(G\).
Their lifts to the derived subgroup \(D\) ensure that this comparison has
trivial image in the cocenter.

## A common finite cover

The crossed law forces each of \(p,q\) to have value \(1\) at the identity.
Their unit fibres are open by local constancy. The Krull neighbourhood
basis gives a finite Galois subextension \(E/F\) of \(\overline F/F\) whose
fixing subgroup lies in both fibres (`at_one`, `common_level`).

Write \(a\) for the point of \(\operatorname{Spec} E\) over \(\overline F\)
given by the inclusion. Since \(D\) is affine, `recover` can use
`GaloisCocycleTowerRecovery.value` and `value_mul` to get crossed values
at this finite level. `ofValues` constructs the corresponding cover
cocycles \(\xi,\zeta\) in \(D\). By `value_refine` and `extend_value`,
\[
  \xi(a,\sigma a)=p_\sigma,\qquad \zeta(a,\sigma a)=q_\sigma.
\]
Thus projection along \(d\) gives cocycles \(A,B\) on one cover, with the
prescribed values \(P_\sigma,Q_\sigma\) in \(G\).

## The inner difference and its quotient

In `on_finite_cover`, `cocenterQuotientExistence` gives a surjection
\(\pi:G\to T\) onto a torus. Its kernel is isomorphic to \(D\) by the
quotient property and representability of the derived subgroup by \(d\).
In particular the kernel is simply connected and smooth, and
`smooth_of_smooth_kernel` gives smoothness of \(\pi\).

`finiteGaloisTwistExistence` constructs the inner form \(H\) for \(B\),
with a local isomorphism \(e:G\to H\) on the cover. Over \(E\) this
identifies the two groups, so connected reductivity ascends from \(G\)
and descends to \(H\). By [inner quotient descent](../../GroupScheme/InnerTwistQuotient.md),
\(\pi\) descends to a smooth surjection \(r:H\to T\) with simply
connected kernel. The [inner difference](../../GroupScheme/CocycleInnerDifference.md)
is the \(H\)-cocycle
\[
  \theta(u,v)=e_u\big(A(u,v)B(u,v)^{-1}\big).
\]
Its image under \(r\) is the corresponding product of the two quotient
values. Both factors are the unit because \(\pi\) kills \(d\)
(`IsDerivedSubgroup.comp_eq_one`). This gives the unit trivialization
globally, without a local-to-global assertion for \(T\).

## From a local comparison to a trivialization

At a real completion \(K\), let \(b\) be the point obtained by composing
`c.embed` with \(a\). For a local Galois element \(s\), `c.commutes` and
naturality turn the given equality into
\[
  B(b,sb)=x A(b,sb)s(x)^{-1}.
\]
Write \(B_s=B(b,sb)\). The discrepancy of \(e\) identifies
\(e_{sb}(s(x^{-1}))\) with \(e_b(B_s s(x^{-1})B_s^{-1})\).
Substituting the comparison above gives
\[
  \theta(b,sb)=z\,s(z)^{-1},\qquad z=e_b(x^{-1}).
\]
This is the calculation in `difference_pair` and `local_difference`.

`trivial_of_pair` turns this equality into triviality of the pulled-back
cover cocycle. It uses `ringTestRestrictScalarsIso` to view \(b\) as an
\(F\)-point of the cover with values in \(\overline K\). The map itself
determines an embedding \(E\to\overline K\) by `coverEmbedding`, and
`coverMap_eq` identifies the resulting cover map with that point. After
transporting \(z\) by the same isomorphism, `value_refine` gives the
Galois coboundary required by
`NumberFieldHasseKernelGaloisLocal.isTrivial_of_galois`.

## Global comparison

`real_trivial` applies the [family version of the quotient reduction](../../GroupScheme/Rational/DerivedQuotientHasseKernel.md),
`Cocycle.isTrivial_of_quotient_and_baseChanges`, to all real places.
It supplies the two inputs as follows.

* Choose a maximal torus \(i:S\to H\). The product of the derived subgroup
  of \(H\) and \(S\) surjects onto \(H\) by
  `derivedMaximalTorusProductSurjectivity`. Since \(r\) kills the derived
  subgroup, \(r\circ i\) surjects onto \(T\). For a family of local points
  \(c_w\) in \(T\), `realQuotientPointApproximation` gives one \(t\in T(F)\)
  and local \(s_w\) in \(S\) with \(c_w=t_w\,r(i(s_w))\). Multiplication
  by the image of \(i(s_w^{-1})\) gives the required common correction.
* For a kernel cocycle trivial at every real place, compare it with the
  unit coboundary using `simplyConnectedRealPlacesInjectivity`. The two
  are globally cohomologous, so the kernel cocycle is trivial.

The quotient and local calculations now imply that \(\theta\) is trivial.
`Cocycle.isTrivial_innerDifference_iff` gives a cochain \(f\) with
\(B(u,v)=f(u)^{-1}A(u,v)f(v)\). Evaluating at \((a,\tau a)\) and taking
\(y=f(a)^{-1}\) yields \(Q_\tau=yP_\tau\tau(y)^{-1}\) for every \(\tau\),
as required in \(G\).
