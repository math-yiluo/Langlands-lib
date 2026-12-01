# Tangent evaluation of one-forms over a base mapping to the field

Let \(R\) be a commutative ring and \(k\) a field with an \(R\)-algebra structure.
Let \(X\) be a \(k\)-scheme with structure map \(f\), and let \(Y\) be an
\(R\)-scheme with structure map \(g\). Write \(X[\varepsilon]\) for the dual-number
thickening `thickening f`, with projection \(X[\varepsilon]\to X\). Maps are
composed from right to left. A morphism
\(a\colon X[\varepsilon]\to Y\) is *over the base* when \(g\circ a\) equals the
projection followed by \(X\to\operatorname{Spec}k\to\operatorname{Spec}R\)
(hypothesis `ha`).

## The scalar thickening map

`scalarThickeningMap a ha` is the induced morphism from \(X[\varepsilon]\) to
the base change \(Y_k=Y\times_R k\) (`scalarScheme g k`). Its composite with
the projection to \(Y\) is \(a\) (`scalarThickeningMap_fst`), and it lies over
\(k\). It lets the field-level tangent evaluation of the Library
(`tangentSectionEvaluation`, `tangentCochainEvaluation`) apply to forms on
\(Y\): first pull them back to \(Y_k\) (`scalarPullOneForms`), then evaluate in
the direction of the thickening.

## Sections and points

- `mapOneAcross_dlog`: logarithmic differentials \(du/u\) are natural under a
  change of coefficients.
- `sectionEquiv_tangentSectionMap_scalar`: the dual-number coordinates of the
  scalar pullback of a section of \(Y\) are its pullback along \(a\).
- `tangentSectionMap_scalar_fst`: the constant coefficient of that pullback is the
  pullback along the reduced map.
- `scalarTangentEvaluation_dlog`: the tangent evaluation of the scalar pullback of
  \(du/u\) is the \(\varepsilon\)-coefficient of the pulled-back unit, divided by
  its constant coefficient.
- `scalarTangentEvaluation_of_projection`: if \(a\) factors through the
  projection \(X[\varepsilon]\to X\), every scalar pullback of a one-form
  evaluates to zero.
- `pointSectionMap`: for a dual-number point
  \(c\colon\operatorname{Spec}k[\varepsilon]\to Y\) over the base and an open
  \(W\) containing its image, pullback of sections is an \(R\)-algebra map
  \(\Gamma(Y,W)\to k[\varepsilon]\).
- `scalarTangentEvaluation_of_structureMap`: if \(a\) is the structure map of
  \(X[\varepsilon]\) followed by such a point \(c\), the tangent evaluation of
  the scalar pullback of a form \(\omega\) is the constant function with value
  the \(\varepsilon\)-evaluation of \(\omega\) at \(c\).
- The `_pulled` variants state the last three facts for forms pulled back along
  a morphism \(q\colon Y\to Y_2\) over \(R\), when \(q\circ a\) has the stated
  factorization.

## Čech cochains

For affine covers \(U\) of \(X\) and \(V\) of \(Y\), and a chart assignment
\(\alpha\) with \(X[\varepsilon]|_{U_i}\) mapping into \(V_{\alpha(i)}\):

- `scalarTangentCochainEvaluation`: the \(\operatorname{algebraMap}R\,k\)-semilinear
  map from \(p\)-cochains of relative one-forms on \(V\) to \(p\)-cochains of
  functions on \(U\), namely scalar pullback followed by
  `tangentCochainEvaluation`. It commutes with the Čech differentials
  (`cechD_scalarTangentCochainEvaluation`).
- `scalarTangentOverlapCocycle`: a degree-two de Rham cocycle on \(V\) with zero
  function component has a Čech-closed one-form component. Its evaluation is a
  degree-one function cocycle on \(U\).
- `scalarTangentOverlapClass_eq_of_degreeTwo_class_eq`: for smooth separated \(Y\),
  a finite cover \(V\) and surjective `toStructureH1 g V`, the class of this
  cocycle depends only on the degree-two de Rham class. Two such
  representatives differ by the differential of a one-form cochain
  (`exists_form_boundary_of_eq_degreeTwo_class`), and the evaluation of that
  cochain is the required function coboundary.
- `scalarTangentOverlapCocycle_firstChern`: for a line bundle \(L\) on \(Y\)
  trivialized on \(V\), suppose the pullback of \(a^*L\) along the zero section
  is identified with the structure sheaf. Then evaluating the logarithmic first
  Chern cocycle `firstChernCocycle` gives the function cocycle of the normalized
  transitions `tangentFrameCocycle` of \(a^*L\). Chartwise this is
  `scalarTangentEvaluation_dlog` applied to the transition units.
