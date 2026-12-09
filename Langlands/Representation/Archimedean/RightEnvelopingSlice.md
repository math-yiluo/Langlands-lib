# Right enveloping differentiation on a translated abelian slice

`rightEnvelopingSliceEvaluation` sends an enveloping element to the germ of its right derivative of a test function restricted to a smooth slice. The map is complex-linear in the enveloping element.

Suppose \(\chi\) takes addition on a real normed space to multiplication in the group and takes zero to the identity. On the slice \(y \mapsto a\chi(y)\), the identity \(a\chi(y+z)=a\chi(y)\chi(z)\) identifies translation by \(z\) in the parameter space with right multiplication by \(\chi(z)\). Differentiating at \(z=0\) gives the right directional derivative in the image of the tangent map of \(\chi\). The proof of `rightEnvelopingSliceEvaluation_directional` extends this identity tensor-linearly to the complexified parameter space, where it identifies left multiplication by the enveloping generator with `SmoothCartesianGerm.complexDirectional`.
