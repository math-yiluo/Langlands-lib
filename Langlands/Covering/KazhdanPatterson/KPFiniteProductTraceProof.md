# Computing the finite product trace

`kpFiniteProductTrace` proves `KPFiniteProductTraceStatement` by combining `RestrictedTensor.localProd_trace` with `kpCompressedFactorTrace`.

For each selected place choose a nonzero vector in the irreducible model and use `exists_rankOne_of_ne_zero` to obtain a smooth rank-one endomorphism $e_v=w_v\otimes ψ_v$ with $ψ_v(w_v)=1$. These endomorphisms are Hecke operators by admissibility and irreducibility. Write $M(z)$ for the local product associated to the family $z$, and $L=M(e)$. The local product laws give $LM(z)=M(z)$ whenever $e_v z_v=z_v$ and $z_v$ is smooth of finite rank in the sense of `IsSmoothFiniteRank`. In particular $L^2=L$.

The outside idempotent $P$ commutes with $L$. By `localProd_comp_ne_zero` their product $Q=LP$ is a nonzero idempotent. It commutes with the archimedean action and with $X$. To compute $Qπ(g)Q$, write it as $L(Pπ(g)P)L$. Replace the middle term by the assumed scalar times the selected local translations times $P$, commute $P$ past the rightmost $L$, and use `localProd_sandwich` on the selected translations. This gives a scalar multiple of $Q$.

Now `kpCompressedFactorTrace` gives $\operatorname{tr}(XQ)=\operatorname{tr}(Y)$ and trace class for $XB$ whenever $QB=B$. Apply this to $B=M(z)P$ for the auxiliary families with $e_v z_v=z_v$, using commutation with $P$ and the product identity above. These are precisely the trace-class inputs of `localProd_trace` with identity local automorphisms. That theorem applied to the integrated Schwartz–Bruhat tests gives the product of the finite-rank traces times $\operatorname{tr}(LXP)$. The former are the character distributions, and $LXP=XQ$ gives the claimed normalization.
