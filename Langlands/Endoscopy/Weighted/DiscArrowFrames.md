# Open frames of the arrows in discrete loop coordinates

This is the frame calculation for `DiscLoopArrows`. Fix a framed action,
discrete coordinate equivalences for the modifications and the local
objects, and the compatibility of the action with those coordinates.
Use the inverse equivalence to represent two labels $x,y$ by $M,N$.
A discrete arrow consists of a translating label $z$ taking $x$ to $y$
and a specified isomorphism $i:G(z)\simeq R$ of its gluing with the
global difference.

`discreteRealization` uses `discreteArrowsEquiv` to pass to the quotient
of representatives, then `Representative.quotientEquiv` to obtain an
arrow $v$ from the translate of the object of $M$ by $R$ to the object
of $N$. Write $f_M,f_N$ for their open frames, $j,r$ for restriction
on translating objects and acted-on objects respectively, and $s_z$
for the inverse gluing frame of the translating modification.
`discrete_frame_spec` gives
\[
 \operatorname{identify}(R,M,f_M,s_z\,;\,j(i))\,;\,r(v)=f_N,
\]
where composition is in diagrammatic order and $M$ in the second slot
denotes its underlying object. Indeed the discrete arrow determines a
representative with precisely that comparison. Its local arrow is the
preimage of the equality of labels under the fully faithful coordinate
functor, using the counits on all three labels. The displayed assertion
is `Representative.frame_spec` on this representative.

If an equivalence $g$ moves a target twist to the source, the corresponding
arrow before moving the twist is $g^{-1}(v)$. The same formula holds
with $g(g^{-1}(v))$ in place of $v$, by cancellation. `discrete_shift_spec`
allows any equivalence of the indicated types for this last step.
