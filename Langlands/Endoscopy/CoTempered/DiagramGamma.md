# From the mixed normalizers to the scalar of the main diagram

`MainDiagram.DiagramGammaStatement` concerns the change of parameters between
Step 3 of AGIKMS Theorem 6.5.1 and the displayed scalar in the theorem.
It is a statement about the [modified Artin factors](../Parameter/NormalizedGamma.md).

Take a $p$-adic field $F$ and a finite extension $E$ in its fixed algebraic
closure. Use the identity on $W_E$ or the action $c$ of a quadratic lift,
extended trivially on each special linear group. `weilAction` uses the given
lift and its square. The identity case also makes sense for $E$ other than $F$.
Fix one additive character and one Haar measure of $E$ throughout. The
application uses the trace character and its self-dual measure.

Write $A=\psi_{\rm GL}$ and $B=\psi_0$ for the two Arthur representations,
$X=\phi_A$ and $Y=\phi_B$ for their associated Langlands representations,
and $Z=\phi_{\pi_0}$ for a Langlands representation of the same dimension as
$Y$. Assume conjugate self-duality of $A,B,Z$ and an invertible matrix
intertwining the two infinitesimal parameters $\lambda_Y,\lambda_Z$ on
$W_E$. Irreducibility of $A$ and a choice of packet are unnecessary here.

For $T=Y,Z$, `mixedFactor` gives $M_T(z)=\gamma_A(z,X\otimes T^\vee,\psi_E)$.
The statement identifies the following two functions pointwise in the
Library's total division convention.

\[
 \frac{M_Y(z)}{M_Z(z)}=
 \frac{\gamma_A(z,U,\psi_E)}{\gamma_A(z,V,\psi_E)},\qquad
 U=\phi_{{}^c A}\otimes Y,\qquad V=\phi_{{}^c A}\otimes Z.
\]

It also asks for nonvanishing of both $M_T$ on a punctured neighbourhood
of zero. The right side must have holomorphic extension at zero with value
$(-1)^{m_U-m_V}$, where $m_T$ is the signed order of $L(1+z,T)$ at zero.
This is a unit even if the individual factors have zeros or poles. The
claim concerns the extension of the quotient, without assigning a quotient
of individual special values.

The comparison uses the case of Proposition A.1.2 accessible through
[common infinitesimal parameters](../Parameter/GammaCancellation.md),
combined with the order calculation of Lemma 1.7.3. The residual
intertwiner is an explicit hypothesis. The statement leaves open its
construction from packet data, the decomposition of the adjoint factors
in the operator normalizations, and the arithmetic evaluation in §7.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7 pp. 25–26, Theorem 6.5.1 p. 114 and Steps 3–4 pp. 115–117,
Proposition A.1.2 p. 139.
