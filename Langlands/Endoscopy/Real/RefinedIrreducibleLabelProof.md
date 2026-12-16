# Classification and dual trace of irreducible refined labels

`Langlands.Endoscopy.Real.refinedIrreducibleLabel` proves
`RefinedIrreducibleLabelStatement` for independent universes of $D,C,A,V$.
Let $p:D\twoheadrightarrow C$ have abelian target, let $q:C\to A$ be any
homomorphism and fix $\eta:\ker q\to\mathbb C^\times$. The character
extending $\eta$ is unique **for a given representation** $R$ of $D$ in
the specified fibre. Different representations in that fibre can correspond
to different extensions.

## From containment to a scalar extension

Suppose $R$ is irreducible and $x\ne 0$ witnesses `ContainsKernelLabel`.
For $g\in\ker p$ the eigenvalue of $R(g)$ on $x$ is $\eta(1)=1$.
In `ker_le_of_contains`, `Representation.le_comap_invariants` uses normality
of $\ker p$ to make $V^{\ker p}$ a subrepresentation of $R$. It contains
$x$, so irreducibility forces it to be all of $V$. Thus every element of
$\ker p$ acts as the identity.

In `exists_inflated_label`, `Langlands.Clifford.descendRepresentation` now
gives an action $S$ of $C$ on $V$ with $S(p(g))=R(g)$. Surjectivity of $p$
identifies the invariant subspaces of $S$ and its pullback, so
`Langlands.Clifford.isIrreducible_comp_iff_of_surjective` gives irreducibility
of $S$. Since $C$ is abelian and $V$ is finite dimensional over $\mathbb C$,
`Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative` gives
$\dim V=1$.

Apply the determinant to the invertible operators of $S$ to obtain the
character $\chi:C\to\mathbb C^\times$. On a line every endomorphism is
$a\,\mathrm{id}$, whose determinant is $a$. Hence $R(g)y=\chi(p(g))y$ for
every $y$. Given $k\in\ker q$, lift it to $g\in D$. Then $g\in\ker(qp)$,
so $\chi(k)x=R(g)x=\eta(k)x$. Cancelling $x$ proves the restriction law
for `ComponentExtension q η`. Any linear identification of $V$ with
$\mathbb C$ intertwines $R$ with the scalar action of $\chi\circ p$.

## Converse, trace and uniqueness

For any extension $\rho$ and equivalence to its scalar model,
`label_of_equiv` transfers dimension one to $V$ and applies
`Representation.isIrreducible_of_complex_finrank_eq_one`. The inverse
equivalence sends $1$ to a nonzero vector of the required weight by
intertwining and the restriction law for $\rho$.

By `Representation.char_dual` and `Representation.char_iso`,

$$
\operatorname{tr}(R^\vee(r^{-1}))
=\operatorname{tr}(R(r))
=\operatorname{tr}(\rho(p(r))\,\mathrm{id}_{\mathbb C})
=\rho(p(r)).
$$

The last equality uses linearity of trace and the trace of the identity
on the complex line. This formula determines $\rho$ on the image of $p$,
which is all of $C$, proving uniqueness. The argument imposes neither
finiteness nor commutativity on $D$.

## Source and scope

This algebraic comparison uses the containment convention of Kaletha–Mezo,
§5.2, (5.2.4)–(5.2.5), p. 33, and the dual at the inverse in §6.1, (6.1.1),
p. 38 (`kaletha-mezo-2605-06922-v1-pdf`, SHA-256
`30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`).
The abelian component group and the coefficient in (ECR) motivate the
comparison in AGIKMS, Appendix E.1, pp. 196–197
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Identifying the geometric quotient $p$ and showing that the connected
label descends to $\ker q$ are separate inputs to this application.
