# Maps of similitude schemes after scalar extension

Let $A$ be a finite free algebra with involution over $R$. Given an equivariant identification of $S\otimes_R A$ with a based algebra with involution $C$ over $S$, `presentedBaseChange` identifies the pullback of the similitude group of $A$ with the similitude group of $C$. It composes `baseChangeIso` with `congrIso`.

For equivariant algebra maps $f:A\to B$ and $g:C\to D$ and identifications $e:S\otimes_R A\simeq C$ and $i:S\otimes_R B\simeq D$, `presentedBaseChange_naturality` proves commutation of the resulting scheme square provided
$$ i(1\otimes f(x))=g(e(1\otimes x)) $$
for all $x\in A$. On a test scheme with ring of sections $T$, both paths keep the multiplier. Tensor induction reduces equality on the algebra coordinate to applying $t\otimes_S(-)$ to the displayed equality for each pure tensor $t\otimes_R x$. Equality on all tests gives the scheme identity.
