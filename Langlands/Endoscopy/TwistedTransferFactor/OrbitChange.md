# Simultaneous changes of the relative third term

`OrbitChangeStatement` computes the effect on the pairing in $\Delta_{III}$ of multiplying a geometric cycle by the images of a source invariant and a point of the auxiliary kernel. Given adjoint maps and the stated cycle comparisons, the quotient is the source pairing times the classical auxiliary character. Applying the corrected signs gives the multiplier of the geometric datum on rational conjugates under the torus normalization hypothesis.

The datum indexing `SourceData` in `OrbitChangeStatement` carries the [torus correspondence](../TransferFactor/ToralRelativeStatements.md). The normalization test uses its pairing family, and the kernel pairing in `OrbitChange` uses the torus structure of the induced kernel.

## Comparison of representatives

Use a [geometric datum](GeometricDatum.md) over a nonarchimedean local field of characteristic zero. At a rational source point $p$, `SourceData` fixes the [source torus](Transporter.md), a pairing $Q$ on its twisted complexes, and [compatible coordinates](SourceParameter.md) for $\kappa_p$. For $z$ representing $\operatorname{inv}(p,q)$ write $v=Q(z,\kappa_p)$. The assertion includes independence of $z$ for these fixed data.

Write $d,r$ for two pairing terms, with geometric representatives $x_d,x_r$ and dual representatives $y_d,y_r$. Let $c$ be a rational point of the central kernel $C$ of the auxiliary z-extension. `OrbitChange` takes three maps of geometric complexes to that for $r$, with adjoint dual maps. It requires
$$
x_r\sim i_d(x_d)\,i_p(z)\,i_C(1,c),
$$
including the cycle conditions for the partial and full products. Here $\sim$ denotes equality up to a total boundary. The dual images of $y_r$ must likewise agree up to boundaries with $y_d$, $\kappa_p$ and $(a_C,1)$, respectively. The cochain $a_C$ must satisfy the projection formula `Induces` on all lifts to the endoscopic extension. The pairing for $[1\to C]$ must use the classical torus evaluation on the [z-pair parameter](ZParameter.md).

These hypotheses encode the changes of geometric and dual representatives used separately in Lemma 5.1.C and Theorem 5.1.D. They allow a simultaneous change and do not assert that every pair of matches has such maps. With $D$ and $R$ the pairing values for $d$ and $r$, the conclusion is
$$
R=D\,v\,\lambda'(c).
$$
Thus the prime multiplier from this change is $\lambda'(c)^{-1}v^{-1}$ and the renormalized one is $\lambda_D(c)^{-1}v$. Under `SourceData.Normalized`, the [source pairing comparison](SourcePairing.md) applies to $q=h^{-1}p\alpha(h)$ and gives $\lambda_n(c)^{-1}\omega_n(h)$ in each convention $n$.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 43–45 on the relative pairing, §5.1 pp. 52–57 on the maps for the two changes in Lemma 5.1.C and Theorem 5.1.D.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §4.3 p. 11 on (A.3.13) and §§5.3–5.4 pp. 14–15 on the character conventions and the corrected source multiplier.
