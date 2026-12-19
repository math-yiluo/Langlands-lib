# The Levi Lie algebra normalizes the opposite unipotent Lie algebras

Context: J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.4, p. 146 after (4). The change of variables
\(u \mapsto \mathrm{Ad}(u^{-1})Z - Z\) on the unipotent radical
\(U_{Q_L}\), and the discriminant identity
\(|D^G(Z)| = |D^L(Z)|\,|\det(\mathrm{ad}\,Z|_{\mathfrak u})|^2\), both use
that \(\mathrm{ad}\,Z\) preserves \(\mathfrak u_{Q_L}\) and the opposite
radical \(\bar{\mathfrak u}_{Q_L}\) when \(Z\) lies in the Levi Lie algebra
\(\mathfrak l\). This is a standard structural fact that the source uses
without comment.

## Notation

- \(F\) is a field and \(G\) a connected reductive group over \(F\), given as
  an affine group scheme over `Spec F`.
- \(\nu\) is a cocharacter of \(G\) and \(\mu\) its opposite
  `GroupScheme.Dynamic.oppositeCocharacter ν`. The equation \(\mu = \nu^{-1}\)
  is a hypothesis, so that \(\mu\) can be supplied in any form equal to the
  opposite, for instance the generic cocharacter of the opposite of a
  cocharacter of an integral model.
- \(L = Z_G(\nu)\) is `Dynamic.Affine.centralizerScheme ν` with inclusion
  `Dynamic.Affine.centralizerHom ν`, and
  \(e\colon \mathfrak l \to \mathfrak g\) is the differential of that
  inclusion, `GroupScheme.Lie.targetMapLieHom`, between the rational Lie
  algebras `RationalLie.Space`.
- \(\mathfrak u\) and \(\bar{\mathfrak u}\) are the ranges in \(\mathfrak g\) of
  the differentials (`GroupScheme.Lie.targetMapLinear`) of the inclusions
  `Dynamic.Affine.unipotentHom ν` and `Dynamic.Affine.unipotentHom μ` of
  \(U_G(\nu)\) and \(U_G(\mu)\).
- The instance arguments `IsAffineHom` for \(L\), \(U_G(\nu)\) and
  \(U_G(\mu)\) only make their Lie algebras available.

## Statement

`LeviBracketStatement`: for every \(z \in \mathfrak l\), the operator
\(\mathrm{ad}(e\,z)\) of \(\mathfrak g\) maps \(\mathfrak u\) into
\(\mathfrak u\) and \(\bar{\mathfrak u}\) into \(\bar{\mathfrak u}\).

In the notation of the published `LeviDiscriminantStatement` these are its two
stabilization hypotheses for \(n = \mathfrak u\), \(n_{\mathrm{bar}} =
\bar{\mathfrak u}\); the first is also the hypothesis `hu` of the change of
variables on the unipotent radical.

## Mathematical justification

The cocharacter \(\nu\) acts on \(\mathfrak g\) through the adjoint
representation and decomposes it into weight spaces
\(\mathfrak g = \bigoplus_{i\in\mathbb Z}\mathfrak g_i\). By the dynamic
description of \(P_G(\nu) = Z_G(\nu) \ltimes U_G(\nu)\) (Conrad, Gabber and
Prasad, *Pseudo-reductive groups*, 2nd ed., 2015, Proposition 2.1.8(1),
p. 53, for an affine group of finite presentation over a ring),
\(\operatorname{Lie} Z_G(\nu) = \mathfrak g_0\),
\(\operatorname{Lie} U_G(\nu) = \bigoplus_{i>0}\mathfrak g_i\) and
\(\operatorname{Lie} U_G(\mu) = \bigoplus_{i<0}\mathfrak g_i\), the
differentials of the inclusions being injective. The bracket is
\(\nu\)-equivariant, so
\([\mathfrak g_i, \mathfrak g_j] \subseteq \mathfrak g_{i+j}\); with \(i = 0\)
this gives \([e\,z, \mathfrak u] \subseteq \mathfrak u\) and
\([e\,z, \bar{\mathfrak u}] \subseteq \bar{\mathfrak u}\). Equivalently,
\(Z_G(\nu)\) normalizes \(U_G(\nu)\) and \(U_G(\mu)\), and differentiating the
conjugation action gives the claim.
