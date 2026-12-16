# The effect of scalar extension on a chosen frame

Let $F$ be any `GLFrame.Realization r`. Write $F_R$ for its functor over a
commutative ring $R$. For $f:R\to S$, `pull f r` pulls a torsor back along
$\operatorname{Spec}f$ and changes the structure group along
`groupIso f r`, the canonical `GeneralLinear.baseChangeIso` on `Fin r`.
`TransportStatement` asserts that for every $r$ and $F$ there are natural
isomorphisms, one for each $f$,

$$\alpha_f(P): f^* F_R(P) \longrightarrow F_S(S\otimes_R P)$$

in the groupoid of left fppf general linear torsors, with the following
pointwise descriptions.

* Given $j:S\to U$, a point over $j\circ f$ gives a point of the pullback by
  `rebasePoint`. Applying $\alpha_f(P)$ corresponds under the two frame
  bijections to postcomposition with the canonical comparison
  $U\otimes_R P\simeq U\otimes_S(S\otimes_R P)$.
* Given also $i:R\to T$, $g:T\to U$ with $g\circ i=j\circ f$, a point over
  $i$ gives a point of the pullback by `liftPoint`. Its first projection is the
  original point precomposed with $\operatorname{Spec}g$ and its second projection
  is $\operatorname{Spec}j$. After $\alpha_f(P)$, the corresponding frame is
  `liftFrame`, obtained by scalar extension along $g$ followed by the same
  canonical comparison over $U$.

This internal formulation of base change for frames includes any chosen
trivializing section over an affine test. In particular it applies when the
two tests describe punctured affine bases. It uses no hypothesis on the ring
maps other than commutativity of the displayed square.
