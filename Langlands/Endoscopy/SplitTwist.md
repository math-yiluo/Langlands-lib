# The signed involution at split unitary places

Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, pp. 5–6, chooses the left projection at a split place. Conjugation on the quadratic algebra exchanges the factors. In these coordinates (1.0.1)–(1.0.2) take the form
\[
 \theta(a,b)=(\tau(b),\tau(a)),\qquad
 \tau(g)=\Phi_N\,{}^t(g^{-1})\Phi_N^{-1}.
\]
`splitGLTwist` implements this automorphism on the pair of general linear groups. `splitGLTwist_apply` uses the signed antidiagonal of `Shimura.KottwitzDual`, whose upper right entry is one. The matrix $J$ defining the unitary group on p. 5 instead has all its antidiagonal entries equal to one. The fixed points computed by the signed formula should therefore be interpreted with care. `splitGLTwistContinuous` supplies the continuous equivalence with the same underlying function.

The conjugacy calculation is internal and applies to any group isomorphism $\tau:H\to G$. Define `splitTwist` on $G\times H$ by $(a,b)\mapsto(\tau(b),\tau^{-1}(a))$. The first component $D(\delta)=a\tau(b)$ of $\delta\theta(\delta)$ satisfies
\[
 D((x,y)^{-1}\delta\theta(x,y))=x^{-1}D(\delta)x.
\]
To conjugate $\delta$ to $\delta'=(a',b')$, the first coordinate equation forces $y=\tau^{-1}(a^{-1}xa')$. Once this holds, equality of the norms forces equality in the second coordinate by cancellation and injectivity. Thus `splitTwist.isTwistedConjugate_iff` identifies twisted conjugacy with ordinary conjugacy of the norms, expressed with the identity twist. When $\delta'=\delta$, the same formula inverts first projection on centralizers. `centralizerContinuousEquiv` uses continuity of multiplication on $G$ and continuity of $\tau^{-1}$ to check continuity of the inverse. No comparison of measures or orbital integrals is asserted here.
