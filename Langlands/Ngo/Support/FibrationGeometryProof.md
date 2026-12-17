# Geometry of weak abelian fibrations under base change

`Langlands.Ngo.Support.fibrationGeometry` proves `FibrationGeometryStatement`.
Write \(f:M\to S\) for the structure map and \(a\) for the action of the
commutative group scheme \(P\) over \(S\). The geometric conditions here
come from Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.1.1–3
and 7.2.1–3, pp. 111–114 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The Tate polarizability condition of §7.1.4 is separate.

## Nonempty fibres and purity

Under the weak geometric hypotheses, each residue-field fibre \(M_s\)
has dimension \(d\in\mathbb N\). An empty fibre would have dimension
\(\bot\), even when \(d=0\). Thus \(M_s\) has a point. The homeomorphism
`f.fiberHomeo s` sends it to a point of \(M\) over \(s\), proving
`WeakAbelianFibrationGeometry.surjective`. This supplies the surjectivity
required for the projective pure conditions once we assume projectivity
and componentwise purity.

Conversely, suppose the projective pure conditions hold. Projectivity
implies properness by `StacksIsProjective.isProper`. Surjectivity gives a
point over each \(s\), hence a point in \(M_s\) and an irreducible component
through it. Now
\[
  \dim M_s=\sup_{Z\in\operatorname{Irr}(M_s)}\dim Z=d.
\]
Indeed, `topologicalKrullDim_eq_iSup_irreducibleComponents` gives the
first equality. Purity bounds every term by \(d\), and the chosen component
attains that bound. Smoothness of \(P\) of relative dimension \(d\) and
affineness of the geometric stabilizers are common to both formulations.
This proves `projectivePureFibrationGeometry_iff`.

## Arbitrary pullback

Let \(b:T\to S\) be any morphism. Properness of \(f\) and smoothness of
\(P\to S\) of relative dimension \(d\) persist under pullback. Properness
also gives local finite type, so `topologicalKrullDim_fiber_eq_of_isPullback`
identifies the dimension of the new fibre at \(t\) with that of \(M_{b(t)}\).
For `Lie.pullAction b a`, the stabilizer of a geometric point of
\(M\times_S T\) is isomorphic to the stabilizer of its image in \(M\)
over the same field. `SchemeAction.HasAffineStabilizers.baseChange`
therefore supplies the last weak condition.

Using the equivalence above, it remains in the projective pure case to
pull back projectivity and componentwise purity. `StacksIsProjective.of_isPullback`
applies to the transposed pullback square. At each \(t\), the theorem
`hasPureDimension_locallyFiniteType_fiberBaseChange_iff` transfers purity
from \(M_{b(t)}\) to the new fibre over \(\kappa(t)\). The weak conditions
already give surjectivity of the new map.

## Total dimension

Suppose \(S\) is of finite type over a field. In the projective pure
case, properness supplies local finite type and quasi-compactness of
\(f\). Together with surjectivity and componentwise purity these are the
hypotheses of `pureFiberTotalDimension`, which gives
\[
  \dim M=\dim S+d.
\]
This is the equality used in the proof of Ngô’s Theorem 7.3.1 on p. 115.
It includes the empty base, when both sides equal \(\bot\).
