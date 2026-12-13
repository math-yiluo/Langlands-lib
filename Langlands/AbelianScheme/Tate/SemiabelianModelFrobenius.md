# A common Frobenius power for a split semiabelian presentation

Let $k$ be an algebraic closure of a finite field $F$. Suppose a commutative group scheme $J$ over $k$ has a split semiabelian presentation with toric inclusion $i$ and abelian quotient map $p$. Give $J$ an identification with the pullback of a smooth quasi-compact quasi-separated group over $F$. Write $T$ for the arithmetic Frobenius action from this model on the rational prime-adic Tate module of sections, and use $i,p$ also for the induced Tate maps.

`hasModelFrobeniusPower` proves `HasModelFrobeniusPower`. There exist a finite intermediate field $M$, an abelian scheme $A$ over $M$, a linear identification $w$ of the Tate module of the quotient with that of $A$ at the standard algebraic closure, and positive integers $n,r$ with
\[
 Q=|F|^n=|M|^r,\qquad T^n i(x)=Q i(x),\qquad
 w(p(T^n y))=\operatorname{Fr}_A^r(w(p(y))).
\]
Here $\operatorname{Fr}_A$ is the rational Tate map of the field Frobenius of $A$.

Apply `hasFiniteFieldTateActions` to obtain the quotient model over $M$ and a further finite extension $L$ inside $k$ over which both Tate maps intertwine model actions. Set $r=[L:M]$ and $n=[M:F]r$. Both field powers equal $|L|$, so the test endomorphisms have the same underlying map, and this map fixes $L$. This is `compatiblePowers`. The toric formula follows by iterating the split model calculation and using linearity of $i$. For the quotient, take $w$ from `abelianModelTateEquiv` and apply `abelianModelTateEquiv_action_pow`. The identity `modelTateAction_pow` writes the middle action as the power of the original operator in both equations.
