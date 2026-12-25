# Proof of the coinduced auxiliary torus construction

`Langlands.Endoscopy.TwistedTransferFactor.zPairInduction` proves `ZPairInductionStatement`. It applies the lifting argument of `zPairLift` with a coinduced group in place of the auxiliary torus constructed in Kottwitz–Shelstad §2.2, pp. 21–23.

Write $\tau=\sigma p|_P$. Choose representatives $r(a)\in P$ over $a\in\Gamma$. Put
$$k(a,z)=r(a)z r(a\tau(z))^{-1},\qquad u(z)(a)=\rho(k(a,z)).$$
The element $k(a,z)$ belongs to $\ker\tau$. Multiplication gives $k(a,zy)=k(a,z)k(a\tau(z),y)$. Applying $\rho$ gives the cocycle identity for right translation. The representatives depend continuously on the discrete variable $a$ and the action is continuous by continuity of evaluation at a discrete index. Each coordinate of $u$ is continuous.

Projection to normalized functions is continuous coordinatewise and fixes each normalized function, hence is surjective. Dividing by the orbit of the identity coordinate before translating leaves the projected translate unchanged. Its kernel consists of the functions $f(a)=a\cdot f(1)$. On this kernel use $J(f)=j(f(1))$. Right translation at the identity gives $f(\sigma(t))=\sigma(t)\cdot f(1)$, so $J$ intertwines translation with conjugation by $s(t)$.

For $z\in P\cap\ker p$ we have $k(a,z)=r(a)z r(a)^{-1}$, again in $P\cap\ker p$. The compatibility of the pinned action and $j\rho=i$ on this intersection give
$$j(u(z)(a))=s(p(r(a)))i(z)s(p(r(a)))^{-1}=j(a\cdot\rho(z)).$$
Injectivity of $j$ shows $u(z)$ is the orbit function of $\rho(z)$, with $J(u(z))=i(z)$. Thus $u$ satisfies the required kernel condition and `zPairLift` gives the closed embedding.
