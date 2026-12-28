# Pairing two systems of norm characters with torus points

`NormComparisonStatement` states that for compatible choices the quotient of the two [scaled cochain products](ScaledCochain.md) pairs with a rational torus point by the product of the [χ-data changes](ChiOrbit.md) with the KS exponents. It gives the cocycle identity before pairing, the evaluation for each orbit and the inverse value for the reverse quotient.

Assume the torus correspondence in the form `Toral.IsTorusCorrespondence` of [ToralRelativeStatements](../TransferFactor/ToralRelativeStatements.md), with Weil projection $q$, reciprocity maps `art` and pairing family `pair`. Let $U$ be a torus. For the indivisible set $R$ of `RootValues` $D$, suppose that $N$ into $X^*(U_K)$ and the systems scaled by `D.gScale` and `D.hScale` satisfy the three signed index conditions of [NormQuotient](NormQuotient.md). The statement uses only these conditions on the systems. It does not require that they have been realized as roots of specified groups.

`ChiForms` consists of field and Weil χ-data on $R$, agreeing under `art` on each positive stabilizer. Fix two such families $a,b$ and a common choice of representatives $\Lambda$, transversals and elements as in `IsChiChoice`. Put $c_x$ equal to the orbit cochain at $N(x)$ for the quotient $b_x/a_x$ in Weil form. Write $g,h$ for the products on the two scaled images using the transported choices. Then $c_x$ for $x\in\Lambda$, $g,h$ and $g/h$ are dual cocycles and
$$
  g/h=\prod_{x\in\Lambda}c_x^{m_x},\qquad
  m_x=\operatorname{normExponent}(\operatorname{typeTwo}(D.R,x),D.n(x)).
$$
For $d\in U(F)$ take any [orbit lift](ChiOrbit.md) $t_x$ of $N(x)(d)$. Thus $t_x$ is in the root field, equals the value in the asymmetric case and satisfies $t_x=N(x)(d)\sigma(t_x)$ whenever $\sigma x=-x$. Each $c_x$ pairs with $d$ through its image in the abelianization by $b_x(t_x)/a_x(t_x)$ in field form. The quotient $g/h$ therefore pairs by the product of these ratios with exponents $m_x$, and $h/g$ by the inverse product. This records the order of the two terms for comparison with the change of embeddings in LS (2.6.3).

## Sources

- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §§2.5–2.6 for the orbit cochains and (2.6.3), and §3.5, proof of Lemma 3.5.A for the orbit evaluations.
- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.6 pp. 48–49 for the comparison of multiplicities in change (4.6.3).
