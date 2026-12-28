# Pairs over a base with invertible orbit map

A `QuotientObject G Z` consists of a $G$-torsor $P$ and a $G$-equivariant map $a:P\to Z$. Suppose $G$ is flat and locally of finite presentation and a point $z$ of $Z$ has invertible orbit map $g\mapsto g\cdot z$. The groupoid of pairs then has exactly one arrow between any two objects.

Indeed, the inverse orbit map is equivariant for the regular action on $G$. Composing $a$ with that inverse gives an equivariant map to the trivial torsor. An equivariant map between torsors is invertible, so $a$ is invertible (`isIso_a`). For pairs with maps $a$ and $b$, composing $a$ with $b^{-1}$ gives the equivariant comparison in `isoOfIsIso`. Cancelling $b$ proves uniqueness in `hom_subsingleton`.

For the action from [PicardKernel](PicardKernel.md), translation is through the homomorphism $j:J\to H$. Its orbit map at the unit is $j$ on underlying schemes. The module verifies this equality before and after base change, and shows that invertibility persists after further pullback. The scoped instances `flat_baseChange` and `lfp_baseChange` express the corresponding stability of the hypotheses on $G$.

For a general action, `orbit_pullbackPoint` identifies the orbit map at the pulled back point with the pullback of the original orbit map. The arguments above then apply in the fibre over any test on which that pullback is invertible. The resulting `fiber_isIso_a`, `fiber_subsingleton` and `fiberIso` are used on the open complement and on the punctured discs.
