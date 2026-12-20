# Lang surjectivity and fixed points of a one-dimensional torus

`Langlands.Ngo.Counting.torusKernel` proves
[`TorusKernelStatement`](TorusKernel.md). In Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Example 8.1.15, pp. 141–142
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`),
the torus is the stabilizer of a node. Case (1) uses the split torus
and cases (2) and (3) use the nonsplit torus. The proof works directly
with the given `TorusCoordinate` and needs no splitting of the ambient
extension.

Let $q=|k|$ and let $i$ be the coordinate injection of $\bar k^\times$
onto $\ker c$. Put $N=q-1$ in the split case and $N=q+1$ in the nonsplit
case. Since $q$ casts to zero in $k$ by `Nat.cast_card_eq_zero`, the
image of $N$ in $k$ is respectively $-1$ or $1$. In particular $N$ is
positive and prime to the characteristic.

## The Lang map

For $t\in\bar k^\times$, set $a(t)=i(t^q)$. This lies in $\ker c$ by
`range_eq`. The coordinate identity `frobenius` gives
$\sigma(a(t))=i(t)$ in the split case and $\sigma(a(t))=i(t^{-1})$
in the nonsplit case. Thus in both cases

$$
a(t)\,\sigma(a(t))^{-1}=i(t^N).
$$

The lemma `unit_pow_surjective` applies `IsAlgClosed.exists_pow_nat_eq`
to the underlying field element of a unit. A root of positive degree
cannot vanish, so it too defines a unit. Given $p\in\ker c$, write
$p=i(r)$ and take an $N$th root $t$ of $r$. Then $a(t)$ has Lang
image $p$.

## The fixed kernel

By the same formula and injectivity of $i$, the element $a(t)$ is fixed
if and only if $t^N=1$. Consequently $t\mapsto a(t)$ maps
`rootsOfUnity N (AlgebraicClosure k)` into `FixedKernel c σ`. If
$a(t)=a(u)$, applying $\sigma$ and cancelling $i$ gives either $t=u$
or $t^{-1}=u^{-1}$, proving injectivity. For surjectivity, write a
fixed element as $i(r)$ and this time take a $q$th root $t$ of $r$.
Then $i(r)=a(t)$, so the fixed point criterion gives $t^N=1$.

The nonzero image of $N$ in $k$ supplies `HasEnoughRootsOfUnity` for
$\bar k$ at $N$. The group of roots is finite and has order $N$ by
`HasEnoughRootsOfUnity.natCard_rootsOfUnity`. The bijection transfers
finiteness and this order to the fixed kernel.
