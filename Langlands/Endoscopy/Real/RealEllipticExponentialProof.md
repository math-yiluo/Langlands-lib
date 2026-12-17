# Exponentials for the real form on paired axes

`Langlands.Endoscopy.Real.realEllipticExponential` proves
[`RealEllipticExponentialStatement`](RealEllipticExponentialStatement.md)
for every $m$, including $m=0$. This is the matrix calculation used by
`EllipticExponential.lift_exp` in the local argument for the principal
section. The geometric setting is the real orbit argument of Adams–Kaletha,
[Lemma 3.3.4, pp. 40–41](https://arxiv.org/pdf/2409.13375v1#page=40),
specialized here to the even orthogonal setting of AGIKMS,
[Appendix E.1, pp. 195–197](https://arxiv.org/pdf/2410.13504v3#page=195).

Write $M=\mathtt{matrix}\ X$ and $B=\exp M$. For a permutation $e$ of
the axes, put $R_e(A)_{ij}=A_{e(i),e(j)}$. In `reindex_exp` this is
`Matrix.reindexRingEquiv` for $e^{-1}$. Each entry is a coordinate
projection, so the map is continuous and `NormedSpace.map_exp` gives
$R_e(\exp A)=\exp(R_e(A))$.

## Reality

For $r=\mathtt{realIndex}\ m$, the hypothesis `Rational X` says that
$\overline{R_r(M)}=M$. In `real_exp` entrywise conjugation is transpose
followed by conjugate transpose. Both commute with the exponential by
`Matrix.exp_transpose` and `Matrix.exp_conjTranspose`. Thus
$\overline{R_r(B)}=\exp(\overline{R_r(M)})=B$.

## Pairing and determinant

Let $s$ exchange each axis with its opposite, and set $A^\sharp=R_s(A^T)$.
The identity `skew_entry` gives $M^\sharp=-M$. In `paired_mul_exp`,
commutation with the exponential and the fact that $-M$ commutes with $M$
give

$$
B^\sharp B=\exp(-M)\exp(M)=\exp(0)=I.
$$

In `isometry_exp`, take entry $(s(i),j)$ and replace the summation index
by $s(k)$. Since $s^2=1$, this gives exactly `EllipticFiltration.Isometry`,

$$
\sum_k B_{ki}\,B_{s(k),j}=\delta_{s(i),j}.
$$

Finally, `det_exp` applies the product identity to $Y=\tfrac12 X$.
Set $C=\exp(\mathtt{matrix}\ Y)$. Transpose and simultaneous reindexing
preserve the determinant, so $C^\sharp C=I$ gives $(\det C)^2=1$.
Linearity of the matrix representation and the exponential addition
formula give $B=C^2$, hence $\det B=1$. Only the reality argument uses
`Rational X`.
