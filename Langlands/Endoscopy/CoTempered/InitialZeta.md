# Special values on one Weil block

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.3, printed pp. 126–128, especially Lemma 7.3.1 on p. 127 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

`InitialZetaStatement` states the zeta calculation for the block lengths used in §7.3. Take real $q>1$, positive integers $n=2\alpha+1$, $d=2\beta+1$, a doubled weight $a\in\mathbb Z$, and $z=q^{-\mu}$ of modulus one. The latter coordinate removes the choice of $\mu$ modulo the imaginary period. Set $R=\sqrt q$, $A=R^a$, $B=R^{d-1}$ and $T=\exp(-s\log q)$. Substitution of $\zeta_E(w)=(1-q^{-w})^{-1}$ gives

$$f_{\mu,a/2,\beta}(s)=\left(\frac{-A}{RzT}\right)^{d-1}\frac{1-zTB/A}{1-zTA/B}.$$

`zetaTerm` represents this expression. The conclusions use `LocalFactor.ExtendsAtZero`, which asks for agreement with a holomorphic function on a punctured neighborhood. In particular, when $z=1$ and $a=d-1$, the two last factors $1-T$ cancel before specialization.

With $v=R^{a(d-2)}$, the product at $z,z^{-1}$ for distinct classes has continued value $v^2$. The factor at $-1$ gives $v$. At $1$ the value is $(-1)^{d-1}v$ for $a=d-1$ and $(-1)^dv$ otherwise.

`zetaBlock` multiplies over the doubled weights $2i+1-n$ for $0\le i<n$ and an arbitrary finite multiset $X$ of unit complex numbers invariant under inversion, retaining multiplicities. The continued value is `blockSign n d` raised to the multiplicity of $1$ in $X$. Indeed, the doubled weights sum to zero and include $d-1$ exactly once if $d\le n$ and $n,d$ have the same parity. Thus the sign exponent per trivial class is $nd$ minus the indicator of this event. It is odd precisely for two even lengths with $d\le n$ or two odd lengths with $n<d$. Empty $X$ gives value one.

Identifying the spectral multiset of a specific tensor and deriving the preceding gamma factor expansion from the parameters are separate steps.
