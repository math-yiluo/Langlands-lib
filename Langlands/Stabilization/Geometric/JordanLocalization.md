# Semisimple parts under localization

`Langlands.Stabilization.Geometric.JordanLocalizationStatement` concerns
an extension $K/F$ of fields of characteristic zero and a localization
$\ell$ of a component $C$ over $F$ to a component $D$ over $K$. Its map
on points extends scalars and then applies the specified isomorphism
$C_K\simeq D$ of group schemes.

Let $x,s\in C(F)$ and $t\in D(K)$. Suppose $x$ has semisimple part $s$
and $\ell(x)$ has semisimple part $t$ in the sense of
`Component.HasSemisimplePart`. Then $\ell(s)=t$. Each hypothesis includes
a commuting unipotent factor. Existence of the two decompositions is a
hypothesis throughout.

This is a field comparison used when relating a rational representative
to the local semisimple classes in the orbital expansion of Arthur,
*A stable trace formula. I. General expansions*, §1, pp. 16–19. It is a
consequence of the representation criterion in `Descent.JordanPart`.
One faithful representation over $F$ suffices since scalar extension
preserves semisimplicity of its matrices in characteristic zero and
preserves nilpotence of the difference from the identity.
