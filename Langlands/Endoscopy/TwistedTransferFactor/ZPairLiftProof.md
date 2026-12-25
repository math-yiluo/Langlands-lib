# Proof of the lifting reduction for the pinning action

`Langlands.Endoscopy.TwistedTransferFactor.zPairLift` proves `ZPairLiftStatement`. The argument uses the tori of Kottwitz–Shelstad §2.2, pp. 22–23, in the generality of the statement. It constructs the map on the pinning stabilizer by a ratio of cocycles, so the pushout of the full extension need not be formed.

## Correcting the auxiliary cocycle

If $p(z)=p(y)$ for $z,y\in P$, the element $zy^{-1}$ is in $\ker p$. Applying the cocycle identity to $z=(zy^{-1})y$ gives $\pi u(z)=\pi u(y)$. Consequently $\pi u$ descends to a continuous cocycle $f$ on $W$. Here and again below, `descend` uses a set theoretic section of the quotient map to define a function. Its continuity follows after precomposition with the quotient map.

Surjectivity on first cohomology gives a continuous cocycle $g$ with $f(t)=\pi g(t)\,(t\cdot d)/d$. Lift $d$ to $v\in V$, and multiply $g(t)$ by $(t\cdot v)/v$ so that $\pi g=f$ exactly. Then
$$a(z)=u(z)/g(p(z))$$
is a continuous cocycle in $\ker\pi$. The equivariance of $j$ makes $e(z)=j(a(z))s(p(z))$ a continuous homomorphism over $W$. On $P\cap\ker p$ it agrees with $i$ since $g(1)=1$. The factor $j(a(z))$ commutes with $i(\ker p)$, so $e$ still induces the prescribed conjugation action.

## Descending the section

Write $r(z)=c(p(z))z^{-1}\in\ker p$. Define $d(p(z))=i(r(z))e(z)$. This is independent of $z$ in a fiber because $r(z)(zy^{-1})=r(y)$ there and $e$ agrees with $i$ on $zy^{-1}$. Thus $d$ is continuous. The identity $zr(y)z^{-1}=r(z)^{-1}r(zy)$ and compatibility of $e$ with conjugation give multiplicativity. As $c(p(z))=r(z)z$, the section $d$ implements the conjugation action of $c$. Applying `zPairMap` gives the required closed embedding.
