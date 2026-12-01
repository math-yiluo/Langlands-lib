# Scalar tangent classes of cross cups of first de Rham classes

## Pullback and reduction of function classes

- `structureCocyclePull` and `structurePullH1`: pullback of degree-one function
  cocycles and of their classes (`structureH1`) along a morphism over the base,
  given compatible charts. `structurePullH1_class` computes it on classes.
- `residueStructureMap`: for an \(R\)-scheme \(X\) with finite cover \(U\), a
  field \(k\) over \(R\) and a cover \(U'\) of the base change \(X_k\) refining
  the scalar extension of \(U\) through a chart map \(\gamma\), this is the
  additive reduction \(\operatorname{structureH1}(X,U)\to
  \operatorname{structureH1}(X_k,U')\). It is the scalar pullback
  (`scalarPullStructureH1`) followed by the pullback along the identity with
  chart map \(\gamma\). It is semilinear along \(R\to k\)
  (`residueStructureMap_smul`). On representatives it is
  `reducedFunctionPullback` (`structureCocyclePull_scalar_val`).

## Cross residues

Let \(c\colon\operatorname{Spec}k[\varepsilon]\to Y\) be a dual-number point over
the base lying in the chart of a one-tuple \(\tau_0\).

- `closedFormPointValue`: the \(R\)-linear functional
  \(\operatorname{closedForms}(Y,V)\to k\) given by `pointFormValue`.
- `crossResidue`: the additive map
  \(\operatorname{structureH1}(X,U)\otimes_R\operatorname{closedForms}(Y,V)\to
  \operatorname{structureH1}(X_k,U')\) with
  \(q\otimes\omega\mapsto\lambda_c(\omega)\cdot\operatorname{red}(q)\)
  (`crossResidue_tmul`). Here \(\lambda_c\) is `closedFormPointValue` and red is
  `residueStructureMap`. It is built with `TensorProduct.liftAddHom`, using
  semilinearity of the reduction.
- `closedFormCocycleOf` and `closedFormClass_eq_mkQ`: a compatible family of closed
  forms \(\omega\) is the de Rham cocycle \((0,\omega)\), whose class is
  `closedFormClass`.

## Representatives with zero function part

Let \(P=X\times_R Y\) with product cover \(W\). Let
\(a\colon X_k[\varepsilon]\to P\) be a morphism over the base whose first
component is the projection followed by \(X_k\to X\), and whose second component
is the structure map followed by \(c\). Fix chart maps \(\alpha\) into \(W\) and
\(\gamma\) into \(U\) with the same first coordinate. Assume \(c\) lies in the
second-factor charts of all edges of \(U'\) (hypothesis `hpt`). All schemes are
smooth and separated with finite covers.

- `exists_positiveCocycle_crossCup_closedForm`: take
  \(v\in H^1(X,U)\otimes\operatorname{closedForms}(Y,V)\). Its image
  \((1\otimes\iota)(v)\) has cross cup product (`crossCupH1`) represented by a
  degree-two cocycle \(z\) with zero function part. The class of its scalar
  tangent cocycle (`scalarTangentOverlapCocycle`) is
  \(\operatorname{crossResidue}((\pi\otimes1)(v))\), where \(\pi\) is
  `toStructureH1`.
- `exists_positiveCocycle_crossCup_closedForm_fst`: for
  \(u\in\operatorname{closedForms}(X,U)\otimes H^1(Y,V)\), the cross cup of
  \((\iota\otimes1)(u)\) has a representative with zero function part whose scalar
  tangent class is zero.

## Proofs

Both statements are proved by induction on the tensor. For a pure tensor, the
representative is the cup cochain of the pulled-back cocycles. One factor is a
family of closed forms with zero function part, so the function part of the cup
cochain is zero. The scalar tangent cocycle is computed chartwise by
`scalarTangentCochainEvaluation_cupOne_closedForm` (respectively `_fst`), and
`pointFormValue_eq` makes the point value chart independent. Sums are handled by
adding representatives, since the tangent evaluation is additive.
