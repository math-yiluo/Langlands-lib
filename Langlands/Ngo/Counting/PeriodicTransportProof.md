# Detecting periodic transporters by Frobenius norms

`Langlands.Ngo.Counting.periodicTransport` proves [PeriodicTransportStatement](PeriodicTransport.md). It gives the group calculation connecting a torsion class in the loop quotient to a periodic transporter in the setting of Ngô, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), §§8.2.4–6, pp. 143–144. The criterion uses the stated periodicity of the quotient and Lang equations on the integral kernel. It requires no periodicity assumption on the ambient group.

Write $g^{-1}\sigma(g)=i(z)$. The lemma `frobeniusCoboundary_mul_right` computes the effect of translating the transporter on the right,

$$
(g\,i(d))^{-1}\sigma(g\,i(d))=i(d^{-1}z\rho(d)).
$$

This identity uses only equivariance and the group laws. For any $h^{-1}\sigma(h)=i(a)$, `norm_transport` also gives

$$
i(N_n(a))=h^{-1}\sigma^n(h).
$$

Indeed, the recursion $N_{n+1}(a)=a\rho(N_n(a))$ and equivariance reduce the induction step to cancelling $\sigma(h)$ with its inverse.

By the first part of `loopNorm`, torsion of the class of $\varphi(z)$ gives a lift $a$ of $\varphi(z)$ with $N_n(a)=1$ at some positive length $n$. Since $za^{-1}\in\ker\varphi$, the Lang equation for the first power gives $d\in\ker\varphi$ with $za^{-1}\rho(d)=d$. In the commutative group $T$ this says $d^{-1}z\rho(d)=a$. The two identities now give $\sigma^n(g\,i(d))=g\,i(d)$.

Conversely, suppose $g\,i(d)$ has a positive period $n$ with $d\in\ker\varphi$. The same identities and injectivity of $i$ give $N_n(d^{-1}z\rho(d))=1$. The lemma `periodic_of_frobeniusNorm` supplies periodicity of this lift. Equivariance of $\varphi$ and $\varphi(d)=1$ show that the lift projects to $\varphi(z)$ itself. The reverse implication of `loopNorm` gives torsion.
