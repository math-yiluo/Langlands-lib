# From orbital values to class weights

The ordinary character comparison arises in Arthur, *A stable trace formula I*, §3, pp. 38–39 and §6, pp. 88–89. The compound expansion in (6.6) on p. 89 is
\[
 I_M^{\mathcal E}(\phi',f)=\sum_{\pi\in\Pi(M_V^Z,\zeta_V)}
 \Delta_M(\phi',\pi) I_M^{\mathcal E}(\pi,f).
\]
The following argument gives a sufficient orbital criterion for the integral comparison in `ClassWeights`. It is conditional on the integration formulas and the orbital identities specified below. It does not prove (6.6).

## Integration along the fibres

For a measured space $(X,\mu)$ with topology and continuous parameter $p:X\to Z$, a `ClassChart` uses a base $(R,\nu)$ with label $\ell:R\to Z$, an s-finite measure $dy$ on an auxiliary space, a map $P(r,y)$ into $X$ and a complex weight $J(r,y)$. It requires $p(P(r,y))=\ell(r)$ almost everywhere for the product measure, and for every continuous compactly supported $f$ it requires integrability of the left integrand and the identity
\[
 \int J(r,y)f(P(r,y))\,d(\nu\otimes dy)(r,y)=\int f\,d\mu.
\]
The fibre `value` is $V_f(r)=\int J(r,y)f(P(r,y))\,dy$. For s-finite $\nu$, `evaluate_weight` applies the same hypothesis to $f\cdot(b\circ p)$ with $b$ continuous and complex valued. The parameter identity and Fubini give integrability of $V_f(r)b(\ell(r))$ and
\[
 \int f(x)b(p(x))\,d\mu(x)=\int V_f(r)b(\ell(r))\,d\nu(r).
\]
The argument needs no additional regularity of $\ell$ or uniform bound on $b$.

## Orbital criterion

Use the two product spaces and measures of `ClassMatch`. The maps `leftParameter` and `rightParameter` list their parameters in tensor slot order, using the given equivalence of slots with places. Assume a chart $L$ for the first map and charts $T_i$ for the second maps, all over the same s-finite base with the same label. Write $O_w(r)$ for `Tests.eval` on the orbital quotient in slot $w$, at the supplied orbital index. For a common scalar $s(r)$ accounting for the orbital normalization, assume for each pure tuple $x$ that
\[
 V^L_{\prod_w t_w(x_w)}(r)=s(r)\prod_w O_w(r)(x_w)
\]
almost everywhere, where $t_w$ are the linear test lifts. For the tensor $q$, joint test $f$ and row $d$ assume almost everywhere
\[
 s(r)\operatorname{evaluate}((O_w(r))_w,q)=\sum_i d_i V^{T_i}_f(r).
\]

`ClassMatch.of_orbital` expands $q$ into a finite sum of scalar multiples of pure tensors by tensor induction. Their product tests have compact support by `tsupport_piTensor_subset`. Apply `evaluate_weight` to these tests and to $f$ in each row entry. Move finite sums under the integrals. The two orbital identities identify the integrands after multiplication by the common class weight. Only finitely many pure tuples are used, so the first identity may have a different exceptional set for each tuple. This proves the `ClassMatch` identities for all continuous weights before any character density is chosen.
