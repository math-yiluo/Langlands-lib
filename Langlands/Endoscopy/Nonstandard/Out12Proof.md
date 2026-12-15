# Faithfulness of simultaneous automorphisms on rational characters

`Langlands.Endoscopy.Nonstandard.Isogeny.out12_faithful` proves the internal
comparison `Out12Statement` of [PairedRootData](PairedRootData.md). For a
rational isogeny $\psi$ between based data $A$ and $B$, write $f=\psi^*$
for `ψ.pull` from the second rational character space to the first. If
$(a,b)$ satisfies `ψ.ActsTogether`, the rational weight action $a_{\mathbb Q}$
belongs to `ψ.out12` and determines the pair uniquely.

## Membership

The image calculation `image_preserved` applies whenever $v\circ r=r\circ u$
and $u(S)=S$. Indeed, $v(r(S))=r(u(S))=r(S)$.

On either datum let $c$ be its integral automorphism. The rational weight
map carries $1\otimes x$ to $1\otimes c(x)$. Applying the image calculation
to the whole lattice gives `lattice_preserved` by surjectivity of the weight
equivalence. For `roots_preserved` take $r(i)=1\otimes\alpha_i$. The root
map law `RootPairing.Hom.root_weightMap_apply` gives the required commutation
with the index permutation. The permutation preserves the full index set by
surjectivity and the simple index set by `ActsTogether`.

These three equalities on $A$ give the first three conditions of `out12`.
The character identity $a_{\mathbb Q} f=f b_{\mathbb Q}$ transports the
three equalities on $B$ through $f$ by the same image calculation, giving
the remaining conditions.

## Recovery of the pair

For a second compatible pair $(a',b')$ with the same first rational action,
each $x$ in the second rational character space satisfies
$$
f(b'_{\mathbb Q}x)=a'_{\mathbb Q}(fx)=a_{\mathbb Q}(fx)=f(b_{\mathbb Q}x).
$$
Injectivity of $f$ gives equality of the second rational actions as well.

On each side `eq_of_rational_weight` evaluates equality of rational actions
on $1\otimes x$. The character lattice is free, hence flat over $\mathbb Z$,
and $\mathbb Z$ acts faithfully on $\mathbb Q$. Consequently
`Module.Flat.tensorProduct_mk_injective` recovers equality of the integral
weight maps. `RootPairing.Equiv.weightHom_injective` then recovers equality
of the automorphisms themselves.

The proof uses no cocharacter compatibility beyond taking pairs that already
satisfy `ActsTogether`. Whether an arbitrary element of `out12` admits such
a lift is outside the assertion.
