# Signed permutations and absolute coroots

`Langlands.Endoscopy.ClassicalTits.rootAction` proves
[`RootActionStatement`](TitsRootAction.md) in the [classical torus
coordinates](TitsMatrix.md) used for AGIKMS §1.7 and Appendix A.3.
The argument works for all $n$, including $n=0$.

## The integral lattice

Write $w=(p,f)$ and $\epsilon_i=(-1)^{f(i)}$. The sign belongs to the
source coordinate, so $(wx)_{p(i)}=\epsilon_i x_i$. The identity has
all signs positive. If $b$ has signs $\delta_j$, the composite $b\circ w$
has signs $\epsilon_i\delta_{p(i)}$, which gives the action in function
order by `Coroot.act_comp` in [TitsCentralLatticeProof](TitsCentralLatticeProof.md).

The sign of `w.inverse` at $p(i)$ is again $\epsilon_i$. Consequently
$(w^{-1}(wx))_i=\epsilon_i^2 x_i=x_i$ (`Signed.inverse_act_act`). Applying
this equality to $w^{-1}x$ and cancelling the injective action of $w^{-1}$
gives $w(w^{-1}x)=x$ (`Signed.act_inverse_act`). This supplies a preimage
for every vector. Together with `Coroot.act_injective` it proves bijectivity.

`Signed.dotProduct_act` reindexes the sum by $i=p^{-1}(j)$. At the
coordinate $j$, the two factors have the same sign, so

$$
\sum_j (wx)_j(wy)_j = \sum_i (\epsilon_i x_i)(\epsilon_i y_i)
= \sum_i x_i y_i.
$$

All these identities allow arbitrary sign bits, including negative reversal
in type A.

## The two signs of a coroot

Let $P$ be the positive absolute coroots. Membership of $r$ in $-P$ means
$-r\in P$. The vector $(n,n-1,\ldots,1)$ pairs strictly positively with
every member of $P$, so $r$ and $-r$ cannot both belong to $P$.
`Coroot.neg_not_pos` gives this separation, proving disjointness.

Validity requires every sign to be positive in type A and places no
restriction on signs in the other three kinds. Reindexing the signs for
inversion and multiplying them for composition both preserve validity
(`Signed.valid_inverse` and `Coroot.valid_comp`).

For valid $w$ and $r\in P$, `Coroot.act_sign` gives $wr\in P$ or $-wr\in P$.
Indeed, a signed permutation sends a difference or sum of two distinct axes
to another such vector up to sign. In type A the absence of flips keeps a
difference a difference. In types B and C the additional coroots $2e_i$
and $e_i$, respectively, retain their shape up to sign. For $r\in -P$,
apply the same result to $-r$ and use $w(-r)=-wr$. The alternatives exchange
places, proving $wr\in P\cup(-P)$ in both cases (`Coroot.act_mem_union`).
