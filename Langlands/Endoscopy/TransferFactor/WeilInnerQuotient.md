# Transport in the quotient by the antidiagonal centre

`Weil.Inner.independence_of_pullback` reduces the independence assertion
in Langlands and Shelstad (1987), Theorem 3.7.A, for an inner form in
characteristic zero to compatibility of the two dual points under
transport. This last compatibility is a hypothesis of the lemma.

Consider two evaluations, using tori $T,T'$ and $S,S'$ and quotients
$U,V$ of the corresponding simply connected tori. On each side the
ratio $k=dh^{-1}$ of the two conjugators carries one rational image
to the other. By `compare_tori`, its conjugation on the preimage tori
is defined over $F$. The two resulting isomorphisms preserve the
antidiagonal centre. `descend` uses the quotient descent theorem
`Rigid.exists_hom_of_isInvariantQuotient` to construct $m:U\to V$.

`change_coordinate` computes the new coordinate at $\sigma$ as the
product of the transported old coordinate, the ordinary cocycle
$A(\sigma)=k\sigma(k)^{-1}$ and $u'(\sigma)u(\sigma)^{-1}$. The last
factor is central by `cochain_difference` and occurs on both sides.
`relative_point` uses the kernel of the quotient presentation to
cancel it. If $z,t$ are the old and new relative cocycles and $p,p'$
are the maps from the new preimage tori to $V$, the result is
$$t=m(z)\,p'(A')\,p(A)^{-1}.$$

By hypothesis the old dual element is the pullback of the new one
along $m$. Its two counterparts along $p,p'$ are supplied by the
restriction equations in `IsSUElement`. Naturality and multiplicativity
of the pairing (`Rigid.hasTorusValue_lcClass_of_eq_mul_mul_inv`) thus
multiply the relative term by $w'w^{-1}$ for the ordinary pairings
$w,w'$. By `one_side` and `quasiSplitPart_transport` the quotient of
the two quasi-split parts changes by $w/w'$. Cancelling these units
proves the claimed conditional equality.
