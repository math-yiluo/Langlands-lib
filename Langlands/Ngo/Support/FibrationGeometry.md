# Geometric hypotheses on an abelian fibration

Let \(M\) be a scheme over \(S\), with structure map \(f\), and let a
commutative \(S\)-group scheme \(P\) act on \(M\). The argument `a` is
an actual action in the category of schemes over \(S\).

`WeakAbelianFibrationGeometry P M a d` collects the conditions in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.1.1–3, p. 111.
The map \(f\) is proper, each fibre has dimension \(d\), the group
is smooth of relative dimension \(d\), and the scheme-theoretic
stabilizer of each geometric point of \(M\) is affine. The Tate
polarizability of §7.1.4 is a separate condition.

`ProjectivePureFibrationGeometry` uses the projectivity and purity
conditions of §§7.2.1–3, pp. 113–114. Here `StacksIsProjective` means
that \(f\) admits a closed immersion over \(S\) into the projective
bundle of a quasi-coherent module of finite type on \(S\). We take pure
relative dimension \(d\) over the given base to mean that **each fibre
is nonempty** and every irreducible component of each fibre has
dimension \(d\). The first condition is expressed by surjectivity.
`HasPureDimensionFibers` alone would allow empty fibres, which have
dimension \(\bot\) and need not give the dimension formula used in
§7.3.1, p. 115. For example, a closed point in an affine line has
componentwise pure zero-dimensional fibres but has smaller dimension
than the line.

`FibrationGeometryStatement` identifies the projective pure version with
the first version together with projectivity and componentwise purity.
Both sets of geometric conditions persist under arbitrary base change,
using `GroupScheme.Lie.pullAction` as the action on the pulled-back
scheme. This is the geometric part of the assertion following §7.1.4
on p. 112. Finally, in the projective pure case over a base of finite
type over a field, it gives
\[
  \dim M=\dim S+d.
\]
This last equality uses topological Krull dimension, including its
value \(\bot\) when the base is empty.
