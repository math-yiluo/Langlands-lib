# Full centralizer of the split exchange

`SplitExchangeStatement` realizes the [split twist and first norm component](../SplitTwist.md) on a product of group schemes over a field. It identifies the two maps in the twisted adjoint action, computes their composite, and lifts any model of the full ordinary centralizer of the norm to a model of the full twisted centralizer by a graph embedding.

Let $\tau:H\simeq G$ be an isomorphism over $F$. The automorphism `Exchange.twist` of $G\times H$ first exchanges the factors, then applies $\tau$ and $\tau^{-1}$. On rational points `Exchange.pair` gives the ordered pair of coordinates, in which this is `splitTwist`. For $p=(c,d)$ put $N(p)=c\tau(d)$, denoted by `Exchange.norm`. If $L=\operatorname{Int}(c)\tau$ and $R=\operatorname{Int}(d)\tau^{-1}$, the [twisted adjoint action](../SimultaneousTransfer/AlgebraicOrbit.md) has coordinates $(Ly,Rx)$ and $LR=\operatorname{Int}(N(p))$.

For any $i:Z\to G$ representing the ordinary centralizer of $N(p)$, the map $(i,Ri)$ represents the twisted centralizer of $p$. Indeed, the equations on every test scheme force $y=Rx$ and $LRx=x$. This treats all components, as required by the centralizer test for strong regularity in KS §3.3. It also provides the action whose differential enters KS §4.5. These are direct consequences of the exchange formula. No regularity assumption enters the calculation, and it does not identify the norm with an arbitrary endoscopic correspondence.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §3.3 pp. 28–29 for the full twisted centralizer in strong regularity, §4.5 p. 46 for the adjoint action and its fixed space.
