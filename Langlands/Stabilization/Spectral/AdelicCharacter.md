# Twisted characters on compact-finite adelic tests

## Coordinate and normalization

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II,
X.5.1, printed p. 1204, use the covariance law
\[
  \widetilde\rho(x\gamma y)=\omega(y)\rho(x)\widetilde\rho(\gamma)\rho(y).
\]
Choose a rational origin \(\delta\) and write \(\gamma=g\delta\).
`AdelicTwist` describes the resulting model of the twisted space. Its points
are the actual adelic group in this coordinate, with left and right action
\(g\mapsto xg\theta(y)\), where \(\theta=\operatorname{Ad}(\delta)\)
is given by an automorphism over the number field. The automorphism on adelic
points is `TraceFormula.AdelicGroupAutomorphism.adelicAut`. The character
\(\omega\) is continuous, unitary and trivial on rational points.
With \(U=\widetilde\rho(\delta)\), the law reads
\[
  \rho(\theta(y))U=\omega(y)U\rho(y),\qquad
  \widetilde\rho(g\delta)=\rho(g)U.
\]
This also makes sense for any smooth affine group of finite type in the stated
setting. The definition only needs a compact subgroup at infinity.

`AdelicTwist.Test` consists of functions \(h(g)=f(g\delta)\) satisfying
`IsAdelicTestFunction` and finite under both compact translations in the
**group coordinate**. The two finiteness tests apply right finiteness to
\(h\) and to \(g\mapsto h(g^{-1})\). Thus in the twisted coordinate the
right compact is the inverse image under \(\theta\) of the chosen compact.
For a \(\theta\)-invariant compact these coincide. The measure here is the
library left `Measure.haar` on the full adelic group, transported along
\(g\mapsto g\delta\). No volume or split-center quotient factor is included.

## Representation and trace

`AdelicOmegaRep` uses a continuous action on a Hausdorff complex topological
vector space with separating continuous dual, together with a continuous
linear automorphism \(U\) as above. For each test it requires existence of a
continuous finite-rank operator satisfying
\[
  \ell(T_h v)=\int h(g)\ell(\rho(g)v)\,dg
\]
for all vectors and continuous linear functionals. These scalar integrands are
continuous with compact support. The separating dual determines the operator
uniquely. `integrated` selects it. There is no unitarity condition on \(\rho\).

`core` is the algebraic sum \(M=\sum_h T_h V\). The action of the free
unital complex algebra on tests sends each generator to \(T_h|_M\).
`IsIrreducible` means that \(M\) is dense and simple for this action.
Using words in generators expresses invariance under all test operators.
This is an explicit test-module realization of irreducibility. No equivalence
with general topological irreducibility is asserted here.

`AdelicOmegaRep.character` takes the finite-rank trace
\[
  h\longmapsto \operatorname{tr}_M((T_h U)|_M).
\]
The composite maps into the core by definition, regardless of whether \(U\)
preserves it. It factors through the finite-dimensional range of \(T_h\).
The finite-rank trace can be computed on that range, which contains the
image even on the ambient space.

These realization choices are internal to the character independence argument
used in X.5.3–X.5.4, printed pp. 1207–1208 and 1212–1213. They define the
individual characters before imposing the five conditions on a formal sum
or restricting tests to prescribed local factors.
