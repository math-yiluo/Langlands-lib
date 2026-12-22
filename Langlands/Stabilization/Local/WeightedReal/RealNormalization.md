# Normalization of regular evaluations on the real invariant quotient

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), I.2.4, p. 34, defines the invariant form and quotient.
V.1.3, pp. 474–475, uses this quotient and describes support over a
semisimple class. The following comparison makes these conventions
explicit on the regular indices of `SimultaneousTransfer.Regular`.

## The factor

Fix Haar coordinates from `Transfer.Archimedean.SourceData` and compatible
neutral centralizer measures from `GeometricTransfer.ArchIntegrals.Neutral`.
For a strongly regular point \(p\), let \(Z_p\) be its full rational
stabilizer and \(H_p\) the rational points of the algebraic identity
component. The quotient of stabilizers has counting measure. Put

\[
 D_p=\left|\det(1-\operatorname{Ad}(p)d\alpha\mid
 \mathfrak g/\ker(1-\operatorname{Ad}(p)d\alpha))\right|_{\mathbb R},
 \qquad c_p=\sqrt{D_p}\,[Z_p:H_p].
\]

`realNormalization` is \(c_p\) in \(\mathbb C\). The function `targetRoot`
computes the full square root here. With \(O_p\) the raw `realSourceForm`
using \(Z_p\), the normalized `ArchIntegrals.source` is

\[
 I_p(f)=\sqrt{D_p}\int_{H_p\backslash G(\mathbb R)}
 \omega(x) f(x^{-1}p\alpha(x))\,d\nu_p^0(x)=c_p O_p(f).
\]

The integral means zero for nontrivial restriction to \(H_p\). If the
restriction to \(H_p\) is trivial and that to \(Z_p\) is nontrivial, the
component sum cancels. These conventions agree by `ArchIntegrals.source_neutral`
and `ArchIntegrals.source_apply`.

## The comparison

`RealNormalizationStatement` asserts nonvanishing of \(c_p\), equality
of the two kernels and a linear equivalence \(e\) of the quotients
induced by the identity on tests. It gives the evaluation formula on the
quotient and equality of regular spans in the continuous dual of
`realArchOrbital` after precomposing normalized evaluations with \(e\).

The chart topology `testTopology` and the differential word topology
`ArchTest.Space.topology` are kept separate. For continuous functionals
on the respective quotients that correspond under \(e\), the statement
identifies the two support conditions on every subset and the two
geometric subspaces over one rational semisimple class, `realGeomAt` and
`ArchIntegrals.sourceOver`. It makes no claim that \(e\) is bicontinuous.
