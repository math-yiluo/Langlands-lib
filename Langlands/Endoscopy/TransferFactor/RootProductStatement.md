# The two root products

Langlands and Shelstad, *On the definition of transfer factors*,
`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`,
§§2.3.5 and 2.6.5, the definitions in §§3.3 and 3.6 and Theorem 6.4.A (i)–(ii),
terms $\Delta_{II}$ and $\Delta_{IV}$.

`Langlands.Endoscopy.TransferFactor.Global.RootProductStatement` concerns
these two terms on their common character lattice. Let $L/F$ be a Galois
extension of number fields with a choice `b` of a prolongation of every
place as in `GlobalRoots`. Let $X$ be an additive commutative group with a
Galois action and $R_H\subseteq R$ two finite Galois root sets on $X$.
The theorem takes a rational point $\gamma$ in character coordinates with
$\alpha(\gamma)\ne1$ on $R$, global $a$- and $\chi$-data and a restricted
tensor presentation `IsChiLocalization` of the latter. For tori the common
lattice is obtained by transporting the roots of $H$ along the admissible
isomorphism. Only regularity on roots enters these two terms.

The first conclusion states that the localized $a$-data and point still
satisfy `TransferFactor.IsADatum` and `TransferFactor.IsRationalPoint`.
The two product conclusions use `HasFiniteProduct f 1`, which requires
both that $f(v)=1$ outside a finite set and that $\prod_v f(v)=1$.
The first function is `TransferFactor.deltaII`,
$$v\longmapsto\prod_{\alpha\in \Gamma_v\backslash(R\setminus R_H)}
\chi^{(v)}_\alpha\left((\alpha(\gamma)-1)/a_\alpha\right).$$
The second uses `TransferFactor.deltaIV`. Writing
$P_S=\prod_{\alpha\in S}(\alpha(\gamma)-1)$, it is
$$v\longmapsto\left(\sqrt{\|P_R\|_v}/\sqrt{\|P_{R_H}\|_v}\right)^{m_v}.$$
Here `completionAbs` uses the norm of the completion, and `placePower`
uses $m_v=2$ at complex places and $1$ elsewhere. Indeed the module of
multiplication on $\mathbb C$ is the square of its modulus, so applying
the power to the ratio gives the LS discriminant ratio for the product
formula normalization. The square of the complex modulus itself would
fail the triangle inequality required by Lean's `AbsoluteValue`.

This module states the root part of the theorem. The remaining factors
in LS §6.4 involve cohomological pairings.
