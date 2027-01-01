# The fourth factor and the moving torus determinant

`FourthStatement` identifies the rational source determinant `ksDet` after extension to the algebraic closure with the signed quotient determinant in any norm chart coordinates for the given regular point. Over a nonarchimedean local field the quotient `Transfer.deltaIV` of full moving square roots is `N.twistRoot` times `ksFourth`. The multiplier is nonzero. The latter fourth factor is invariant under geometric twisted conjugacy on both sides and central translation in the auxiliary kernel.

## Descent

Let $N$ be [norm data](../SimultaneousTransfer/GeometricNorm.md) for automorphisms $\alpha,\theta$ of affine group schemes $G,H$ over $F$, with $G$ locally of finite type. Set $a_p=d(\operatorname{Int}(p)\circ\alpha)$ and let $m(a_p)$ denote the determinant of $1-a_p$ modulo its kernel. The datum includes a nonzero $d=N.\mathrm{det}\in F$ descending the analogous determinant on the chart's pinned torus. Define

$$
  D_{\mathrm{KS}}(p)=m(a_p)/d.
$$

Suppose that $p$ has a regular model over $F$ and $p=x^{-1}i(t)e\alpha(x)$ over $\overline F$ in the geometric chart. The first clause gives a regular model at $i(t)e$ and identifies the image of $D_{\mathrm{KS}}(p)$ with `signedChartDet N.chart t`. By [the chart calculation](ChartDiscriminant.md) this is

$$
  (-1)^n\det\left(a_{i(t)e}-1\mid\mathfrak g_{\overline F}/di(\mathfrak t)\right),
  \qquad n=\dim(\mathfrak g_{\overline F}/di(\mathfrak t)).
$$

Here $i(T)$ centralizes the connected fixed group and equals its entire centralizer, the ambient torus of KS §3.3. Thus the determinant uses the quotient of KS §4.5, with the sign change from reversing the difference. No choice of a lift of a determinant from $\overline F$ is needed. The source coordinate hypothesis holds in particular for every match by the definition of `NormData.Related`.

## Local comparison

Assume also that $H$ is locally of finite type. For $\delta$ regular in the auxiliary group, let $D_H(\bar\delta)$ be `sqrtDiscriminant` at its projection, computed with $\theta$. On regular pairs put

$$
  \mathrm{ksFourth}(\delta,p)=\frac{|D_{\mathrm{KS}}(p)|_F^{1/2}}{D_H(\bar\delta)},\qquad
  \mathrm{Transfer.deltaIV}(\delta,p)=|d|_F^{1/2}\,\mathrm{ksFourth}(\delta,p).
$$

The absolute value is residue normalized. In the ordinary target case the denominator is the usual square root of the absolute discriminant. The formula extends to the auxiliary twists of [Auxiliary](../SimultaneousTransfer/Auxiliary.md) and is defined even off the matching locus. The second equality follows from multiplicativity and uses no matching assumption. The stated invariance transfers [geometric invariance of the full quotient](Discriminant.md) across this equality. This comparison concerns only the determinant factors. It does not change the measures in a matching identity.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §3.3 p. 28 for the ambient torus and §4.5 p. 46 for the fourth factor.
