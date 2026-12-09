# Local Whittaker functionals from a global Whittaker coefficient

`Langlands.KazhdanPatterson.kpThetaLocalWhittaker` proves
`Langlands.KazhdanPatterson.KPThetaLocalWhittakerStatement`.
It gives positive rank for the space of Whittaker functionals of each realization
of \(V_0(\omega_v)\) covered by the isotypy hypothesis, for every nontrivial
unitary additive character of \(K_v\).

## Proof

Take the standard global additive character \(\psi_0\). It is trivial on \(K\)
and has nontrivial restriction \(\psi_{0,v}\) at every finite place. The
nonvanishing hypothesis gives \(\phi\in W\) with nonzero Whittaker coefficient
at some \(g\) in the adelic cover. Choose a continuous compatible lift \(L\) of
the adelic upper unipotent group and a covolume-one adelic Haar measure. For each
adelic cover element \(b\), the fundamental-domain integral defines a linear
functional \(A_b\) on the space of continuous rationally invariant functions
on the cover. The comparison with the quotient integral gives \(A_g(\phi)\ne 0\).

Fix a realization of \(V_0(\omega_v)\), with local action \(\pi\). Isotypy
says that the images of the equivariant linear maps \(T\) into \(W\) span
\(W\). If \(A_g\) vanished on each image, the span would lie in its kernel.
Thus some \(T\) and \(z\) have \(A_g(Tz)\ne 0\). Write \(g=bj_v(t)\), where
\(j_v\) is the local embedding and \(b\) commutes with its image. This
factorization comes from isolating the \(v\)-coordinate in a representative
of \(g\) in the restricted product. Then \(\ell=A_b\circ T\) is nonzero
because \(\ell(\pi(t)z)=A_g(Tz)\).

For \(x\) in the lifted local upper unipotent group, the compatible local
splittings identify \(j_v(x)\) with \(L(a_x)\), where \(a_x\) is the adelic
upper unipotent element with the projection of \(x\) at \(v\) and identity
at every other place. The global
simple-root character on \(a_x\) equals the local Whittaker character on \(x\)
formed from \(\psi_{0,v}\). Equivariance of \(T\) and commutation with \(b\)
give \(\ell(\pi(x)y)=A_{L(a_x)b}(Ty)\). The right translate of the upper
unipotent fundamental domain by \(a_x\) is again a fundamental domain, and
right translation preserves the unipotent Haar measure. The integrand is
left invariant under rational unipotents since \(Ty\) is rationally invariant
and \(\psi_0\) is trivial on \(K\). Comparing the integrals over these domains
moves \(L(a_x)\) out of the evaluation at the cost of the local Whittaker
character. This gives the Whittaker identity for \(\ell\).

Every nontrivial unitary additive character of \(K_v\) is obtained from
\(\psi_{0,v}\) by multiplication of its argument by an element of \(K_v^\times\).
The diagonal conjugation in `rank_kpWhittakerFunctionals_scale` preserves the
rank of the space of Whittaker functionals under this change, so the positive
rank obtained for \(\psi_{0,v}\) gives positive rank for the requested character.

## Source

D. A. Kazhdan and S. J. Patterson use the global Whittaker functional in the
proof of Corollary II.2.6 on p. 127. The Whittaker integral and the factorization
into a local component and a component away from the place are on p. 118.
[*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142](https://doi.org/10.1007/BF02698770).
