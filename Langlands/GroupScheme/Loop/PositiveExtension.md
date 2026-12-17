# Extending positive quotients and Picard kernels

Consider a homomorphism $f:G\to H$ over $K[[t]]$ and its extension $g$
to $L[[t]]$, allowing a specified isomorphism on each group as in
`DiscMapExtension`. This construction relates the rational and geometric
kernel groups used in Ngô §3.11, pp. 54–55.

For an $L$-algebra $A$, `positiveEquiv` identifies the positive loops of
an extended group on $A$ with the original positive loops on the underlying
$K$-algebra. Indeed $A[[t]]$ has compatible structures over the two discs.
The identification commutes both with maps of test algebras and with the
given homomorphisms. `pointEquiv` gives the analogous comparison on
ordinary affine points.

`quotientMap` transports a positive quotient map through these equivalences.
`extendQuotient` proves annihilation, lifting after an injective extension
and covering on Noetherian tests. For the last two assertions an auxiliary
$K$-algebra $T$ over $A$ acquires an $L$-structure by composition
$L\to A\to T$. The underlying rings and ring homomorphisms stay unchanged,
so injectivity, Noetherianity and faithful flatness are preserved.

When the disc groups are smooth affine and the source commutative, and
the generic map is invertible, `extendKernel` uses the extended positive
quotient and `PositiveQuotient.kernelPresentation` to obtain a kernel
presentation for $g$. The group is the pullback of the given smooth
kernel group. Invariance of dimension and of Lie colength gives the
dimension identity over $L$.

`SmoothPicardKernel.baseExtension` specializes this to the canonical
pullback. For a finite separable extension $K/k$, `geometricProduct` uses
the geometric product formula for Weil restriction. Each factor, indexed
by a $k$-embedding of $K$ into the algebraically closed field, is the group
of the corresponding extended kernel model.
