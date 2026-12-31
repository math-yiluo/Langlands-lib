# A dilation and descent criterion for singular twisted orbits

`SingularOrbitalReductionStatement` is an internal sufficient condition for
`TwistedSingularOrbitalStatement` in `TwistedDensityReduction`. The latter
asks for an actual quotient orbital integral that converges on every test
and vanishes on the simultaneous kernel of the normalized regular rows.
The point must have no regular model, and the admissible character must be
trivial on its twisted centralizer.

## Adjoint distributions

Over a nonarchimedean local field \(F\) of characteristic zero,
`AdjointDescent.Datum` gives a connected reductive group \(G\) with
continuous unitary character \(\chi\) of \(G(F)\). Write \(V\) for the
derived Lie algebra. The action is rational conjugation restricted to \(V\).
`Covariant` means
\[
 T(f\circ\operatorname{Ad}(g))=\chi(g)T(f).
\]
Support on a set means annihilating every test vanishing there. A
`RegularForm` is covariant and supported on a single orbit of the form
\(a\operatorname{Ad}(G(F))v\) with \(a\in F^\times\) and \(v\in V\)
regular in the ambient Lie algebra in the sense of `LieKernel.Regular`.
Including the scalar explicitly makes reindexing under dilations immediate.
`RegularKernel` means annihilation by all these forms. `Density` extends
this annihilation to every covariant form.

The cone \(N\) consists of vectors on which all continuous invariant
\(F\)-valued functions on the ambient Lie algebra take their values at
zero, as in `LieTrace.NullDirection`. No identification of this set with
the nilpotent cone is assumed in the definitions.

* `AdjointNullHomogeneityStatement` requires, for \(d=\dim_F V>0\), a
  scalar \(s\) with \(s^n\to 0\) and a finite list of complex roots \(c\).
  Each satisfies \(\delta(s)<|c|^2\), where \(\delta(s)\) is the \(d\)-th
  power of the additive Haar modulus of \(s\) on \(F\). Every covariant
  form supported on \(N\) annihilates the result of applying the factors
  \(D_s-c\) in list order to any test, with \(D_sf(v)=f(s^{-1}v)\).
  The strict inequality separates each root from the reciprocal values
  \(\delta(s)/c'\) arising under Fourier transform.
* `AdjointOffNullStatement` assumes density for all data over \(F\) of
  smaller derived dimension. It requires annihilation by all covariant
  forms for tests in the regular kernel vanishing on \(N\). In dimension
  zero the vanishing hypothesis drops out, giving the induction base.

## Twisted orbits

* `TwistedOrbitMassStatement` requires for every source and point a
  subgroup of the twisted centralizer and compatible orbital measure
  giving finite mass to preimages of compact sets under the orbit map.
  This is a condition on the unweighted quotient measure.
* `TwistedRegularSliceStatement` concerns the points and characters of
  `TwistedSingularOrbitalStatement`. It asks for one adjoint datum and
  one linear map \(L\) from group tests to tests on \(V\). For each
  regular form \(S\) and each finite family of group tests, \(S\circ L\)
  agrees on that family with a scalar multiple of a single normalized
  twisted regular row. The row and scalar may depend on the family.
  Every distribution supported on the given twisted orbit with the
  prescribed pullback covariance must equal \(S\circ L\) for some
  covariant \(S\) supported on \(N\).

The two slice conditions express the desired effects of descent at the
semisimple part of the point. Agreement on finite families allows the
choice of nearby regular points to depend on local constancy of the tests.
All four assertions are hypotheses of the criterion.

## Origin

The motivation is the use of Shalika germs and descent for vanishing in
J.-L. Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§5.5 Remark (1), p. 126, as discussed in `TwistedDensityReduction.md`.
The four hypotheses and the Fourier dilation approach are internal
formulations. Source ID `waldspurger-2012-formule-traces-locale-tordue`,
SHA-256 `1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`.
