# Relative transfer for inner forms at infinite places

These statements use Langlands and Shelstad, *On the definition of transfer
factors* (1987), §§3.4 and 3.7, Theorem 3.7.A and Lemmas 4.1.A and 4.1.C.
Let $F$ be a characteristic-zero field isomorphic to $\mathbb R$ or
$\mathbb C$ with separable closure $K$, $G$ quasi-split and $G'$ its
inner form. Fix the [Weil transfer data](WeilRelativeStatements.md),
including the L-group presentation for $H$, and an isomorphism
$\psi:G'(K)\to G(K)$ induced over $K$. In the relative formula of
[ArchFactors](ArchFactors.md), let $Q_i$ be the product omitting
$\Delta_{III_1}$ on the quasi-split side of pair $i=(h_i,g_i)$.
Use the sign representative on the quotient torus $U_{ij}$ to obtain
$$
 r_{ij}=\frac{Q_i}{Q_j}\langle\operatorname{inv}(i,j),s_{U_{ij}}\rangle.
$$
The absolute value argument is arbitrary, with the usual real absolute
value or complex modulus intended. The local degree enters $\Delta_{IV}$.
The comparisons are of witnessed values for strongly regular elements on
the group side. They do not assert existence of choices.

* `InnerFormRelativeFactorIndependenceStatement` says that $r_{ij}$ is
  single-valued, even allowing different cochains realizing $\psi$ and
  different presentations of the quotient torus.
* `InnerFormRelativeFactorTransitivityStatement` fixes a common cochain
  for the three evaluations and asserts $r_{12}r_{23}=r_{13}$.
* `InnerFormRelativeFactorConjugacyStatement` uses ordinary endoscopic data
  and a fixed cochain. Replacing $h_i$ by an $H(K)$-conjugate in $H(F)$
  and $g_i$ by a $G'(F)$-conjugate preserves $r_{ij}$ for fixed $j$.
* `InnerFormQuasiSplitCompatibilityStatement` takes $G'=G$, $\psi$ the
  identity and cochain one. The §3.7 formula agrees with the ratio of the
  two quasi-split products. In particular the §3.4 pairing has the order
  of arguments used in `Arch.IsInnerFormRelativeFactorValue`.

The propositions are in `Arch.Weil`. This module states the comparisons.
