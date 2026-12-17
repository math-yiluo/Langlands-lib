# Proof of the unramified cocycle calculation

`Langlands.Ngo.Counting.cyclicCocycle` proves `CyclicCocycleStatement` for the comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2.4–5, pp. 143–144.

For the forward direction, expand $z(iF)=z(F(F^{-1}iF))$ for $i\in I$. Normality and triviality on $I$ give $i\cdot z(F)=z(F)$. The unit fibre of a cocycle is a subgroup, open by local constancy. Apply `ProfiniteCohomology.exists_pow_mem_of_isOpen` to obtain a positive power of $F$ in that subgroup, and expand the cocycle at this power by induction.

For the reverse direction, let $N_n(a)=1$ with $n>0$. The norm concatenation formula `frobeniusNorm_add` gives $N_{k+n}(a)=N_k(a)$ and hence $N_{m\bmod n}(a)=N_m(a)$. Compose the locally constant homomorphism $v:\Gamma\to\mathbb Z/n$ supplied by `IsFrobeniusLift` with the norm at the least nonnegative representative. The resulting locally constant function $c$ takes $F^m i$ to $N_m(a)$ for $i\in I$. All norms are fixed by $I$ by normality. Fix $g\in\Gamma$ and let $r$ represent its exponent modulo $n$. At $x=F^m i$, the identity
\[
c(xg)=N_{m+r}(a)=N_m(a)\,(F^m\cdot N_r(a))=c(x)\,(x\cdot c(g))
\]
extends to every $x$ by local constancy and the density of the elements $F^m i$ (`Langlands.IsLocallyConstant.eq_of_eqOn_dense`). This also covers $n=1$. Every cocycle as in the statement agrees on the same dense set, which gives uniqueness.
