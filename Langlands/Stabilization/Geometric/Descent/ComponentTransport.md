# Transport and scalar extension of component schemes

Arthur, *A stable trace formula II. Global descent formulas*, §1 p. 14 and
§2 p. 25, uses the local and global rational points of the component
scheme. To compare them one needs to identify the model obtained by base
change with the chosen model at a place. This internal construction works
for smooth affine groups over arbitrary fields.

For models $m,n$ of the component quotients of $H,K$ and an isomorphism
$e:H\to K$, `transport` is the unique isomorphism $a$ for which
$$a\circ p_m=p_n\circ e.$$
Indeed the restriction of $e$ to identity components is an isomorphism,
so $p_n\circ e$ and $p_m$ are fppf quotients with the same kernel.
The projections are quasi-compact by affineness, so the comparison and
uniqueness theorems for such quotients apply.

For an extension $L/F$ and an isomorphism $H_L\simeq A$, `extendPoints`
extends the rational points of the component scheme of $H$ to $L$ and
then applies `transport` to the model for $A$. Injectivity follows by
cancelling the isomorphism and using injectivity of scalar extension on
affine points. `extendPoints_projection` proves the expected formula on
components admitting rational representatives by naturality of extension
and the defining equation for `transport`. The map is defined on every
rational point of the component scheme.
