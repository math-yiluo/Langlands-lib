# Lifting a torsion twist to the Galois kernel

`Langlands.Ngo.Counting.twistKernel` proves [TwistKernelStatement](TwistKernel.md). It formalizes the passage from an ambient loop coboundary to a neutral ambient Galois class in Ngô, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Lemma 8.2.6, p. 144. The comparison of §8.2.4, p. 143, enters through the given `IsFrobeniusComparison`. The transporter convention is that of §1.5.1, p. 14. In the notation of p. 145, a representative $r$ satisfying $r^{-1}j_\xi\sigma(r)=1$ gives the transporter $g=r^{-1}$, so $g^{-1}\sigma(g)=j_\xi$.

## The lift and its endpoint

Given $g^{-1}\sigma(g)=i(z)$ with torsion projected class, [periodicTransport](PeriodicTransportProof.md) gives $d\in\ker\varphi$ for which $g\,i(d)$ is periodic. The hypothesis on $J$ lifts this translate to $u\in B^I$. Take $v\in B^I$ representing $F(u)$ with $J(v)=\sigma(J(u))$. By `frobeniusCoboundary_mul_right`,

$$
J(u^{-1}v)=(g\,i(d))^{-1}\sigma(g\,i(d))=i(d^{-1}z\rho(d)).
$$

The stabilizer hypothesis supplies $b=u^{-1}v\in B_x$ and $a=\iota(b)\in A^I$ with $j(a)=d^{-1}z\rho(d)$.

The lemma `rational_endpoint` shows that $ux$ is fixed by $\Gamma$. Since $b$ stabilizes $x$ and $x$ is rational, $F$ fixes $ux$, hence so does each $F^n$ for $n\ge 0$. The map $\gamma\mapsto \gamma(u)x$ is locally constant, so its fiber at $ux$ is closed. Inertia fixes $u$, so the fiber contains every $F^n k$ for $k\in I$. These elements are dense by `IsFrobeniusLift`, and the fiber is all of $\Gamma$.

## The two images of the invariant

The stabilizer cocycle $q(\gamma)=u^{-1}\gamma(u)$ is locally constant by local constancy of the orbit map of $u$. Its inclusion in $B$ is the change of the trivial cocycle by $u$, proving neutrality in ambient cohomology. The image $\iota q$ is trivial on inertia and has value $a$ at $F$. Thus `IsFrobeniusComparison` applies with the identity cochain. It sends the mapped invariant to the class of $\varphi(j(a))$. This is the requested class since $\varphi(d)=1$ and $\varphi(\rho(d))=s(\varphi(d))=1$.
