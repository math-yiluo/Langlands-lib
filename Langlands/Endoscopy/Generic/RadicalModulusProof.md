# The relative Haar character of conjugation

`Langlands.Endoscopy.Generic.radicalModulus` proves `RadicalModulusStatement`.
Write $S=\ker\omega_x$, $d=\dim_F(Y/S)$ and $\chi=\texttt{distribHaarChar}\ F$.
For each $t\in F^\times$ take the given $u$ with $ux=t^2x$, let $T$ be
its linear action on $Y$ and let $\alpha$ be conjugation by $u$.
Since multiplication by $t^2$ commutes with $G$ and is invertible,
$G_{ux}=G_x$. Thus $\alpha$ restricts to an automorphism of $G_x$.

## Determinant on the quotient

Invariance and linearity in the first variable give
\[
 t^2\omega_x(Ty,Tz)=\omega_x(y,z).
\]
Surjectivity of $T$ and $t\ne 0$ imply $Ty\in S$ exactly when $y\in S$.
Write $R=T|_S$ and let $\bar T$ be the induced map on $Y/S$. Alternation
makes $S$ a radical in the second argument too, so the form descends to
a bilinear form $\beta$ on $Y/S$. Testing against all quotient classes
shows that its kernel is zero. Hence $i(v)=\beta(v,-)$ identifies the
quotient with its dual.

The displayed identity makes $A=t\bar T$ an isometry. In dual coordinates,
$A^*\circ(i A i^{-1})=1$, so $1=(\det A)^2=(t^d\det\bar T)^2$.
The restriction and quotient determinant formula gives
$(t^d\det T)^2=(\det R)^2$. Applying $\chi$ to this equality of units
and taking nonnegative square roots yields
\[
 \frac{\chi(\det R)}{\chi(\det T)}=\chi(t)^d.
\]

## From linear maps to group automorphisms

In `LocalHaarChart.modulus`, choose a compact neighborhood $K$ of zero
on which $e(Ty)=\alpha(e(y))$ and such that both $K$ and $TK$ lie in the
region of volume equality. For the chart's Haar measures $\mu,\nu$,
write $\delta_G(\alpha)$ for `mulEquivHaarChar` applied to $\alpha$.
The comap formula gives
\[
 \delta_G(\alpha)\mu(K)=\nu(\alpha(e(K)))=\mu(TK)
   =\chi(\det T)\mu(K).
\]
The last step uses `map_linearEquiv_addHaar` on **the inverse** of $T$,
since the preimage of $K$ under that inverse is $TK$. The mass of $K$
is positive and finite, so it cancels.

The charts agree near zero on $S$. By continuity of $R$, this equality
holds at both $y$ and $Ry$ for all sufficiently small $y\in S$. Ambient
equivariance therefore gives $e'(Ry)=\alpha(e'(y))$ in the stabilizer.
The same volume argument there gives $\delta_{G_x}(\alpha|_{G_x})=\chi(\det R)$.
The ratio with $\delta_G(\alpha)$ is exactly $\chi(t)^d$ as required by
`OrbitModulus`. Each chart uses its own normalization.
