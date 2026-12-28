# Realizing the split binary principal transfer

`BinaryRealizationStatement` is an internal sufficient condition for `LocalSystem.BinaryRay`, together with an index-two presentation acting by inversion. The field and both groups of points have universe `u`, and the representation universe of the local system is `max u h`. The proposition concerns every parameter at `binaryIndex F`, including a repeated weight. This file states the implication and defines its hypotheses.

## Coordinates and representation

`BinaryGL.Chart` extends `BinaryCoordinate` by a group isomorphism from the full split binary orthogonal group. On the special group it agrees with the specified identification, and the composite from $F^\times$ to the open identity component is a homeomorphism. The equation for `sourceMatrix` fixes the split coordinates. The action of the specified reflection on these coordinates is inversion. These are the split binary coordinates of `EvenOrthogonal.BinaryStatement`. The topology on the other component is determined by translation.

On $G=\mathrm{GL}_2(F)$ the twist is `Endoscopy.glTwist` for the identity field automorphism, with its signed antidiagonal pinning. A topological group isomorphism $\alpha$ must transport this twist and the given Haar measure $\mu$ to the ones in `PacketTable.PrincipalData`. The representation pulled back by $\alpha$ must be equivalent to the normalized smooth induction from the upper Borel of $(\chi,\chi^{-1})$. Concretely, `lines` uses the two scalar representations of the singleton blocks via determinant, and `series` uses `LocalFieldData.normalizedProductInduced`. The order is available from the witness of `BinaryWeight` for the **same** geometric reciprocity isomorphism as in the conclusion. No distinctness condition is imposed.

For a nontrivial unitary additive character the pulled-back extension must fix a nonzero functional for the standard upper unipotent character. This is the Whittaker normalization on the actual operator, as in the principal comparison in Arthur, *The Endoscopic Classification of Representations*, §2.2, and `Generic.PrincipalRealizationStatement`. The hypotheses do not prescribe a trace or set the operator equal to the identity.

## Geometric convention

The matching hypothesis is a sufficient criterion for the table's existing pointwise predicate at its principal embedding. For each $s\in F^\times$ with $s^2\ne1$, take $\delta_s=\operatorname{diag}(s,1)$. `Orbits` supplies a `Tempered.LeviOrbitMeasure` at each such lift. The quotient measure is compatible with $\mu$ and the supplied centralizer measure in the sense of `QuotientIntegration.IsCompatible`. The centralizer measure gives its intersection with $\mathrm{GL}_2(\mathcal O)$ the volume that the table Haar gives the image of $\mathcal O^\times$ in the connected torus. This specifies the scale in the coordinate $x\mapsto\operatorname{diag}(x,x^{-1})$ on the twisted centralizer, with $x$ corresponding to the torus coordinate $s$.

Write $b(s)$ for the connected test in the chart. `Regular` asks for the following equation at every regular $s$.

$$
 |(1-s)(1-s^{-1})|_F^{1/2}
 \int_{G_{\delta_s\theta}\backslash G} f(g^{-1}\delta_s\theta(g))\,d\dot g
 = \tfrac12\bigl(b(s)+b(s^{-1})\bigr).
$$

The absolute value is residue-normalized. For any pair satisfying the equations, the hypothesis requires matching of $f\circ\alpha^{-1}$ with $b$. It does not assert existence of such a pair. The half-sum follows the reflection convention of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, §1.6, Remark 1.6.2(3). The factor of two from the full orthogonal group in the character equation is separately built into `BinaryRay`.

The scalar convention is substantive. Compare Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §4.5 and §5.5. Here the factor uses the two root directions. Indeed $\theta(g)=g/\det g$ in rank two, so the two root eigenvalues of $\operatorname{Ad}(\delta_s)d\theta$ are $s,s^{-1}$. On the diagonal Lie algebra it acts by $(a,b)\mapsto(-b,-a)$. Removing the fixed direction leaves an additional eigenvalue $-1$. Thus a square root computed from the **full** determinant on the Lie quotient contributes an extra $|2|_F^{1/2}$. With the same measures it would rescale a matching twisted test and its trace by $|2|_F^{-1/2}$. At residue characteristic two the two conventions differ. Applying this statement to data described using the full determinant requires accounting for the compensating constant in the transfer factor or measures. The implication into principal matching with the displayed normalization is an explicit realization hypothesis, independent of any packet character identity.
