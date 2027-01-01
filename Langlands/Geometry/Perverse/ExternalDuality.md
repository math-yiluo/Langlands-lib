# Duality and external products in the middle heart

`externalHeart` proves that the external product of two middle perverse
sheaves on $X$ over a finite field is perverse on the square. This is
the heart-preservation input to the amplification argument.

For a morphism $f:Y\to X$, the exceptional projection formula gives a
natural isomorphism
$$
f_!(-)\otimes A \simeq f_!(-\otimes f^* A).
$$
By braiding and the tensor–Hom adjunction, the corresponding right
adjoints identify $f^!\operatorname{RHom}(A,-)$ with
$\operatorname{RHom}(f^*A,f^!(-))$. Evaluate at the dualizing complex
and use its compatibility with extraordinary pullback. This constructs
`shriekDualIso`, an isomorphism $f^!D_X A\simeq D_Y f^* A$.

On the square, apply `kunnethVerdierMap` to $D_X A$ and $B$. The
isomorphism theorem for this map and `shriekDualIso` give
$$
D_X A\boxtimes D_X B
\simeq \operatorname{RHom}(p_2^*B,p_1^!D_X A)
\simeq \operatorname{RHom}(p_2^*B,D_{X\times X}p_1^*A).
$$
Internal currying identifies the last object with
$D_{X\times X}(A\boxtimes B)$. This is `externalDualIso`.

`externalUpper` gives the upper middle bound directly. For the lower
bound, `middleDuality` gives upper bounds on both duals. Apply
`externalUpper` to these, transport the result along `externalDualIso`,
and use `middleDuality` on the square. This argument takes place in
the bounded constructible category before Weil realization.
