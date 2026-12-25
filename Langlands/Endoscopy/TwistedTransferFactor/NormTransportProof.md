# Proof of transport under changes of norm diagram

`Langlands.Endoscopy.TwistedTransferFactor.normTransport` proves [NormTransportStatement](NormTransport.md) by a bijective change of the three parameters in the defining relation of the class image.

## Hypotheses used

In the first assertion, $K$ is any field, $G$ and $H$ are affine group schemes over $K$ with automorphisms $\theta$ and $\beta$, and $N,M$ are two norm charts for $(\theta,\beta)$. The automorphisms $g$ of $G(K)$ and $h$ of $H(K)$ commute with the maps induced by $\theta$ and $\beta$ on points, and `CarriesDiagram N M g h` holds: there are group isomorphisms $s$ and $r$ from the torus point groups of $N$ to those of $M$, points $x\in G(K)$, $y\in H(K)$ and $u$ in the source torus of $M$ such that, with $i,j$ the torus inclusions and $e,e'$ the origins,
\[
 r\xi_N=\xi_Ms,\quad g(i_N(t))=x^{-1}i_M(s(t))x,\quad h(j_N(v))=y^{-1}j_M(r(v))y,
\]
\[
 g(e_N)=(i_M(u)e_M)^x,\qquad h(e'_N)=(j_M(\xi_M(u))e'_M)^y.
\]
Here $p^x=x^{-1}p\theta(x)$ on $G$ and $\gamma^y=y^{-1}\gamma\beta(y)$ on $H$. Neither `WeylCompatibility`, algebraic closedness, nor any property of the charts beyond their torus inclusions, origins and $\xi$ enters the proof.

In the second assertion, $F$ is any field, $N$ is a norm chart for the scalar extensions $\theta_{\bar F},\beta_{\bar F}$ to the algebraic closure $\bar F$, $\sigma\in\operatorname{Aut}(\bar F/F)$, and $g,h$ are the [coefficient actions](../../GroupScheme/GaloisPointRational.md) of $\sigma$ on $G(\bar F)$ and $H(\bar F)$; the hypothesis is `CarriesDiagram N N g h`.

## Reparametrizing representatives

`change_origin` is the following identity. Let $g$ commute with $\theta$ on points, and suppose $g(a)=x^{-1}bx$ and $g(e)=f^x$. Then for every $z$,
\[
 g\big((ae)^z\big)=(bf)^{x\,g(z)},
\]
since $g(z^{-1}ae\theta(z))=g(z)^{-1}x^{-1}b\,x\,x^{-1}f\theta(x)\,\theta(g(z))$.

On the source take $a=i_N(t)$, $b=i_M(s(t))$ and $f=i_M(u)e_M$, so that $bf=i_M(s(t)u)e_M$. On the target take $a=j_N(\xi_N(t))$, $f=j_M(\xi_M(u))e'_M$ and, by the commuting square, $b=j_M(r(\xi_N(t)))=j_M(\xi_M(s(t)))$, so that $bf=j_M(\xi_M(s(t)u))e'_M$. The two translated representatives therefore have the common torus parameter $s(t)u$ in $M$, and a witness $(t,z,w)$ for $q\in$ `classImage N γH` becomes the witness
\[
 (s(t)u,\ x\,g(z),\ y\,h(w))
\]
for $g(q)\in$ `classImage M (h γH)`. This proves $g(A_N(\gamma_H))\subseteq A_M(h(\gamma_H))$.

For the reverse inclusion, each coordinate map of the parameter change is surjective: $t\mapsto s(t)u$ because $s$ is bijective, and $z\mapsto x\,g(z)$, $w\mapsto y\,h(w)$ because $g,h$ are bijective. Given a witness $(v,z',w')$ for $p\in A_M(h(\gamma_H))$, choose preimages $(t,z,w)$. Then $q=(i_N(t)e_N)^z$ satisfies $g(q)=p$, and $h\big((j_N(\xi_N(t))e'_N)^w\big)=h(\gamma_H)$, so injectivity of $h$ shows that $(t,z,w)$ is a witness for $q\in A_N(\gamma_H)$.

## Galois action

For $\sigma\in\operatorname{Aut}(\bar F/F)$, [rationalConjugate_naturality](../../GroupScheme/IdentityComponentRationalGalois.md) applied to the morphisms $\theta$ and $\beta$ defined over $F$ gives the commutation of $g$ and $h$ with $\theta_{\bar F}$ and $\beta_{\bar F}$ on points. Under the hypothesis `CarriesDiagram N N g h`, the first assertion with $M=N$ gives $g(A_N(\gamma_H))=A_N(h(\gamma_H))$.

## Source

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §§3.2–3.3 pp. 26–28, (3.2.1)–(3.3.1) and the equivariance assertion of Theorem 3.3.A. The argument implements the torus-coordinate calculation with the explicit compatibility hypotheses of [NormTransport](NormTransport.md).
