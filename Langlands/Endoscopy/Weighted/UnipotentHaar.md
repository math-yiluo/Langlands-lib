# Integral normalizations of Haar measures on a unipotent radical and its Lie algebra

Context: J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.4, p. 146 after (4). The integral over
\(U_{Q_L}(F)\) uses the Haar measure \(du\) normalized by the hyperspecial
compact subgroup, and the change of variables
\(u \mapsto N = \mathrm{Ad}(u^{-1})Z - Z\) produces an integral over
\(\mathfrak u_{Q_L}(F)\) against the Haar measure \(dN\) for which the
integral lattice \(\mathfrak k \cap \mathfrak u_{Q_L}(F)\) has volume one.
`UnipotentHaarStatement` asserts that these normalized measures exist and that
the integral Lie lattice is compact and open, so that its unit test is a
locally constant compactly supported function.

## Notation

- \(F\) is a nonarchimedean local field, \(G\) a connected reductive group
  over \(F\) and \(M\) an integral model of \(G\) over \(\mathcal O_F\)
  (`GroupScheme.IntegralModel`) whose special fibre is connected reductive;
  \(K = M(\mathcal O_F)\) is `M.integralPoints`.
- \(\chi\) is a cocharacter of the model and \(\lambda\) its generic
  cocharacter `M.genericCocharacter χ`. \(U = U_G(\lambda)\); its rational
  points form the subgroup
  `IntegralModel.subgroupFunctorPoints (Dynamic.unipotent λ)` of \(G(F)\).
- \(\mathfrak g\) is `RationalLie.Space G`, with the topology `moduleTopology F`
  and its Borel \(\sigma\)-algebra. \(\mathfrak u \subseteq \mathfrak g\) is the
  range of the differential (`GroupScheme.Lie.targetMapLinear`) of the inclusion
  `Dynamic.Affine.unipotentHom λ`, with the subspace topology.
- \(\mathfrak k\) is the integral Lie lattice `RationalLie.lattice M`, the image
  of the Lie algebra of the model.
- \(G(F)\) carries `rationalPointTopology F` and its Borel \(\sigma\)-algebra;
  \(U(F)\) carries the subspace topology and the induced \(\sigma\)-algebra.

These are the same topologies and \(\sigma\)-algebras as in the change of
variables `UnipotentPushforwardStatement` of the module
`Langlands.Endoscopy.Weighted.UnipotentPushforward`, which takes a Haar
measure \(du\) on \(U(F)\) with \(du(U(F)\cap K) = 1\) and a Haar measure
\(dN\) on \(\mathfrak u\) with \(dN(\mathfrak u \cap \mathfrak k) = 1\) as
arguments.

## Statement

`UnipotentHaarStatement`: under these assumptions,

1. \(\mathfrak k\) is compact and open in \(\mathfrak g\);
2. there is a Haar measure \(du\) on \(U(F)\) with
   \(du(U(F) \cap K) = 1\);
3. there is an additive Haar measure \(dN\) on \(\mathfrak u\) with
   \(dN(\mathfrak u \cap \mathfrak k) = 1\).

## Mathematical justification

The model is flat and of finite type with smooth fibres (both fibres are
connected reductive), hence smooth over \(\mathcal O_F\). Its Lie algebra is
then a free \(\mathcal O_F\)-module whose image \(\mathfrak k\) spans
\(\mathfrak g\) over \(F\); in coordinates for a basis of \(\mathfrak k\) it is
\(\mathcal O_F^n \subseteq F^n\), which is compact and open. The subspace
\(\mathfrak u\) is closed, so \(\mathfrak u \cap \mathfrak k\) is a compact
open subgroup of the locally compact group \(\mathfrak u\), and the Haar
measure normalized by it exists.

The unipotent radical \(U_G(\lambda)\) is a closed subgroup scheme of \(G\), so
\(U(F)\) is a closed subgroup of the locally compact group \(G(F)\). The group
\(K\) is compact and open in \(G(F)\), so \(U(F) \cap K\) is a compact open
subgroup of \(U(F)\), and the Haar measure of \(U(F)\) normalized by it
exists.
