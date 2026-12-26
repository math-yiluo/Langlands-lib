# Change of the auxiliary compact subgroups

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.7.1, printed p. 872, define the compact subgroups used to normalize $\Delta_V[d,u]$ in (3). The proof of the lemma of VII.7.4, pp. 876–877, computes the change as $u$ varies. Fix the rational class and write $W=V'\setminus V$. At $w\in W$ let $m_w(a)$ be the local component of $a\in X=G_{\eta[d]}(F_{V'\setminus V})$, and $h_w=h_w[d]$. With $\pi_w$ the map from the simply connected cover into the ambient group, the definition is

$$
K_{\rm sc,w}[d,a]=\{x:(m_w(a)h_w)^{-1}\pi_w(x)(m_w(a)h_w)\in K_w\}.
$$

`AuxiliaryPlace.level` implements this preimage. The image of the cover lies in the centralizer in the application. `lift` expresses equivariance of $\pi_w$ for the given conjugation on the cover. At a fixed matching pair, suppress the endoscopic argument and put $D_w(a)=\Delta_w[d,a](\bar y,x)$. `Laws` requires a nonzero initial value, invariance under transport of both the compact and the argument, and covariance in the argument for the new compact by $\chi_w(a)^{-1}=\omega_H(m_w(a))^{-1}$.

`DescentLevelsStatement` gives conjugacy of the compact subgroups, nonvanishing for each $a$, and the formulas

$$
\frac{D_w(1)}{D_w(a)}=\chi_w(a)^{-1},\qquad
\frac{\prod_w D_w(1)}{\prod_w D_w(a)}=\chi(a)^{-1},\qquad
\chi(a)=\prod_w\chi_w(a).
$$

The last equality defining the total character is an input. At $V$ the order of the local factors reverses. Take $a=s(t)$ for the chosen representatives. The hypothesis of independence of the complete factor equates the matching row for $a$ times $\prod_w D_w(a)$ with the base row times $\prod_w D_w(1)$. It uses the same measures and indices for both rows. The conclusion is the normalization of `DescentAuxiliary`, followed by $T_t=\chi(s(t))^{-1}T$ on the orbital quotient if the base regular evaluations determine classes. This gives $\bar f[y,u]=\omega_H(u)^{-1}\bar f[y,1]$. The repeated $u$ on the right of the isolated transfer equality on p. 877 is read as $1$ in agreement with the preceding factor ratio and the sum immediately following it.

The statement isolates this implication. It takes the local transport laws, product compatibility, independence of the complete factor and the transfer properties as inputs. No construction of hyperspecial groups or of normalized transfer factors is asserted.
