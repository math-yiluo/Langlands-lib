# Proof of the normalization criterion for corrected products

`absolute` proves [AbsoluteStatement](Absolute.md). The first assertion follows from the specification of the unique Tate–Nakayama value. `compareProducts` collects the factors of the prime product in the order of `Bifactor.relative` and takes the inverse to obtain the renormalized product.

An absolute solution gives transitivity by multiplying two consecutive quotients. Inverting if necessary gives transitivity for the prime product. `ofAbsolute` cancels the ratios of the splitting and root terms in succession, leaving transitivity of the inverse third term.

Conversely, given transitivity and a reference $o$, inversion gives $C(x,o)/C(y,o)=C(x,y)$ for the direct third term $C$. In `atReference_absolute` this identity suffices to verify the quotient equation for both one-variable products. The empty set carries the constant solution with value one vacuously. Multiplying a solution by the discriminant function changes the quotient by the ratio of discriminants, which can also be cancelled.

For any solution $b$ and any other solution $f$, `isAbsolute_iff_scalar` compares the two ratios at $(x,o)$. Their equality gives $f(x)=(f(o)/b(o))b(x)$, and evaluation at $o$ forces this scalar. For a prescribed value $c$ the proof uses $(c/b(o))b(x)$ and compares quotients at $(x,o)$ again to show uniqueness.
