# The orthogonal image and its transporters

`Langlands.Endoscopy.Real.orthogonalParity` proves
[`OrthogonalParityStatement`](OrthogonalParityStatement.md) for every
$m\geq 0$, group $\Gamma$ and character $\chi:\Gamma\to\mathbf Z^\times$.
Write $n=m+1$ and $\chi_{\mathbf C}=\mathtt{complexSign}(\chi)$.
The standard images of sections over $\chi$, up to linear equivalence, are
exactly the representations satisfying
[`ForEvenO`](../Parameter/ConjugateDuality.md) for $n$ and $\chi_{\mathbf C}$.
For two sections the test for linear equivalence allows transporters in
both components of the orthogonal group.

This is the algebraic comparison behind the sign and determinant for
$\mathrm O_{2n}^{\eta}$ in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §1.5, pp. 19–20,
and the disconnected dual group in Appendix E.1, pp. 195–196
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The comparison uses no continuity, algebraicity, boundedness or
semisimplicity assumptions on the representations.

## Coordinates and the prescribed form

Let $V=\mathtt{Space}\ m\ \mathbf C$ with the split pairing $B$ of
[`EvenOrthogonal.form`](../Classical/EvenOrthogonal.md) at $d=1$.
`model` bundles $B$ as a complex bilinear form. The identity involution and
sign $+1$ give symmetry, and
[`form_nondegenerate`](../Classical/EvenOrthogonalGeometry.md) gives
nondegeneracy. If $e:V\to\mathbf C^{2n}$ takes coordinates in
`orthogonalBasis m`, `linearize` sends a matrix $g$ to the automorphism
$L(g)=e^{-1}ge$. It preserves determinants by `LinearMap.det_toLin` and
recovers each full isometry from its matrix under `orthogonalGL`.

In `parity_iff` the untwisted conjugation data have $c=\mathrm{id}$ and
$d=1$, so the parity $+1$ equation reduces to ordinary symmetry. Transport
of bilinear forms along $e$ and $e^{-1}$ identifies a parity witness for
$\rho$ with a nondegenerate symmetric form on $V$ invariant under $L\circ\rho$.

Write $R_\varphi=\varphi.\mathtt{toFull}$ and
$r_\varphi=\varphi.\mathtt{toGL}$, so $L\circ r_\varphi=R_\varphi$.
By [`orthogonalSection`](OrthogonalSectionProof.md), $R_\varphi$ has the
prescribed determinant. Since it preserves $B$, `section_parity` gives
`ForEvenO` for $r_\varphi$. Conversely, if $L\circ\sigma$ preserves $B$
and $\det\sigma=\chi_{\mathbf C}$, `section_of_model` restricts its codomain
to the full isometry group. Surjectivity in `orthogonalSection` gives a
section with this realization. Injectivity of $L$ gives $r_\varphi=\sigma$.

## Recognizing the image up to linear equivalence

Suppose $\rho$ satisfies `ForEvenO`, and let $D$ be its invariant form on
$V$. Apply [`invariant_symmetric_congruence`](OrthogonalParityStatement.md)
to $B,D$ with the family consisting only of the identity. This gives
$T$ with $B(Tx,Ty)=D(x,y)$. Take $P$ with $L(P)=T$. The conjugate
$\sigma=P\rho P^{-1}$ preserves the model in the sense that

$$
 B(L(\sigma(\gamma))Tx,L(\sigma(\gamma))Ty)
 =D(L(\rho(\gamma))x,L(\rho(\gamma))y)=B(Tx,Ty).
$$

Here $T$ is onto. The determinant stays fixed by
[`parityChangeBasis`](../Parameter/ParityChangeBasisProof.md). Thus
$\sigma=r_\varphi$ for some section and $P^{-1}$ intertwines $r_\varphi$
with $\rho$. In the opposite direction the given intertwiner expresses
$\rho$ as a conjugate of $r_\varphi$. Applying `parityChangeBasis` to
`section_parity` transports both parity and determinant.

## Correcting the intertwiner

Suppose $g$ intertwines $r_\varphi$ with $r_\psi$. Then $G=L(g)$
intertwines $R_\varphi$ with $R_\psi$. The pullback $D(x,y)=B(Gx,Gy)$
is invariant under $R_\varphi$ because $R_\psi$ preserves $B$. Now apply
`invariant_symmetric_congruence` to $B,D$ with the family $R_\varphi$.
The resulting $T$ satisfies $B(Tx,Ty)=D(x,y)$ and commutes with $R_\varphi$.
Consequently $q=GT^{-1}$ still intertwines the two actions, and

$$
 B(qx,qy)=D(T^{-1}x,T^{-1}y)=B(x,y).
$$

This gives `isometric_intertwiner`. By
[`assemble_bijective`](../Classical/EvenOrthogonalComponentProof.md),
write $q=\mathtt{assemble}(h,a)$ for $h\in\mathrm{SO}_{2n}(\mathbf C)$ and
$a\in\mathbf Z^\times$. The transporter equivalence in `orthogonalSection`
gives `φ.Intertwines ψ h a`. Conversely, this relation makes
$\mathtt{assemble}(h,a)$ an orthogonal intertwiner, and applying
`orthogonalGL` gives the required matrix. The sign $a$ is existential,
so this argument does not require special orthogonal conjugacy.
