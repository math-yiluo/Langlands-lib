# Standard realization of even orthogonal sections

`Langlands.Endoscopy.Real.orthogonalSection` proves
[`OrthogonalSectionStatement`](OrthogonalSectionStatement.md) for every
$m\geq 0$, group $\Gamma$ and character $\chi:\Gamma\to A=\mathbf Z^\times$.
It gives the algebraic comparison underlying the use of the full orthogonal
group in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix E.1, pp. 195–196 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The proof needs no continuity, discreteness or finiteness assumption.

Write $H=\mathrm{SO}_{2m+2}(\mathbf C)$, $O=\mathrm O_{2m+2}(\mathbf C)$,
$e=\mathtt{epsilon}$ and $j=\mathtt{component}$, so $j(-1)=e$. Let
$\alpha$ be the action of $A$ on $H$ by conjugation through $j$.
The two homomorphisms used in the proof are

$$
 B:H\rtimes_\alpha A\longrightarrow O,\quad (h,a)\longmapsto h j(a),
 \qquad
 S:H\rtimes_{\alpha\circ\chi}\Gamma\longrightarrow O,\quad
 (h,\gamma)\longmapsto h j(\chi(\gamma)).
$$

Here $B$ is `assemble` and $S$ is `standard`. The [component decomposition](../Classical/EvenOrthogonalComponentProof.md)
gives bijectivity of $B$ and computes $\det B(h,a)$ as the image of $a$ in $\mathbf C$.

## Recovering the section

For fixed $\gamma$, right cancellation of $j(\chi(\gamma))$ shows that
$S$ is injective on the fibre over $\gamma$ (`standard_eq_iff`). A section
$\varphi$ has the form $\varphi(\gamma)=(c_\varphi(\gamma),\gamma)$, so
its realization $\rho_\varphi=S\circ\varphi$ satisfies

$$
 \rho_\varphi(\gamma)=B(c_\varphi(\gamma),\chi(\gamma)).
$$

Thus `det_assemble` gives the prescribed determinant, and fibrewise
injectivity recovers $\varphi$ from $\rho_\varphi$.

Conversely, given $\rho$ of determinant $\chi$, `lift_image` writes
$\rho(\gamma)=B(h,a)$ using `assemble_bijective`. The determinant formula
and injectivity of $\mathbf Z\to\mathbf C$ give $a=\chi(\gamma)$. Choose
such a lift $f(\gamma)=(h,\gamma)$ for each $\gamma$. Both
$f(\gamma\delta)$ and $f(\gamma)f(\delta)$ lie over $\gamma\delta$ and
have standard image $\rho(\gamma\delta)$ by multiplicativity of $S$ and
$\rho$. They are equal by `standard_eq_iff`. This makes $f$ a homomorphic
section and proves surjectivity. `standard_equiv` packages the bijection.

## Transporters and centralizers

For $s=(h,a)$, `transports_iff` uses injectivity of $B$ to rewrite
$B(s)\rho_\varphi(\gamma)=\rho_\psi(\gamma)B(s)$ as equality of two
products in $H\rtimes_\alpha A$. Their second coordinates agree because
$A$ is abelian. Their first coordinates give exactly `Intertwines` when
taken for all $\gamma$,

$$
 h\,\alpha(a)(c_\varphi(\gamma))
 =c_\psi(\gamma)\,\alpha(\chi(\gamma))(h).
$$

Taking $\psi=\varphi$ tests membership in the full centralizer since
`centralizes_iff` expresses centralizing the range as pointwise commutation.
For the dual centralizer, `dualCentralizer_eq` compares $(h,1)\varphi(\gamma)$
and $\varphi(\gamma)(h,1)$ directly in the group over $\Gamma$. Both
project to $\gamma$ and $S(h,1)=h$. Fibrewise injectivity therefore
identifies this commutation test with membership in the special centralizer.

Finally, `stable_iff` takes $s=(h,-1)$ and $\psi=\varphi$. Since $B(s)=he$,
commutation with $x=\rho_\varphi(\gamma)$ means $hex=xhe$. Moving the
right factors across the equality gives $h(exe^{-1})h^{-1}=x$. The same
$h\in H$ works for every $\gamma$ in either formulation, proving the
claimed equivalence of stability conditions.
