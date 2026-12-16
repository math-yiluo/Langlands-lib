# Restricting rational Dieudonné maps to integral modules

## Restriction on modules

`Langlands.DieudonneModule.exists_hom_of_integral` works with any two
Dieudonné modules \(M,N\) over a perfect field \(k\) of characteristic \(p\).
Put \(W=W(k)\) and \(L=\operatorname{Frac}(W)\). Let
\(\varphi:L\otimes_W M\to L\otimes_W N\) be \(L\)-linear and commute with
rational Frobenius. Suppose every \(\varphi(1\otimes x)\) has the form
\(1\otimes y\) with \(y\in N\).

Choose one such \(y=t(x)\) for each \(x\). The map \(i(y)=1\otimes y\) is
injective by `Module.Flat.tensorProduct_mk_injective`, since \(N\) is free
and \(W\) embeds in \(L\). The composite \(i\circ t\) is \(W\)-linear, so
injectivity shows that \(t\) preserves addition and scalar multiplication.
Applying Frobenius equivariance to \(1\otimes x\) and cancelling \(i\) gives
\(tF_M=F_Nt\), since Witt Frobenius fixes \(1\).

To check Verschiebung, compute
\[
  F_N t V_M(x) = t F_M V_M(x) = p\,t(x) = F_N V_N t(x).
\]
Apply \(V_N\) to both sides. The relation \(V_N F_N=p\) and injectivity
of multiplication by \(p\) on the free Witt module \(N\) give
\(tV_M=V_Nt\). Thus \(t\) is a Dieudonné homomorphism. Its scalar extension
agrees with \(\varphi\) on each \(a\otimes x=a\,(1\otimes x)\), which
proves equality by tensor product extensionality.

## Return to towers

`Langlands.DieudonneRealization.exists_ofHom_of_rationalMap_integral` applies
the restriction result to `D.rationalMap f` using `D.rationalMap_intertwines`.
For \(f:G\to H\) rational, the source module is \(D(H)\) and the target
module is \(D(G)\). Surjectivity of `D.mapHom G H` gives a tower morphism
\(h:G\to H\) realizing the restricted map. By `D.rationalMap_ofHom`, the
rationalization of \(h\) realizes its scalar extension. Finally,
`D.rationalMap_injective` gives the equality of rational tower morphisms
\(f=\operatorname{ofHom}(h)\).
