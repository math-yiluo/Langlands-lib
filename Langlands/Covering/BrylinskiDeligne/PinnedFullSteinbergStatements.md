# Presentation, universality and kernel symbol of the full pinned Steinberg group

The module `Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergStatements` defines three
propositions about the full Steinberg group of a pinned split simply connected group, in which
Steinberg's relations (A), (B) and (B′) are imposed together:

- `PinnedFullSteinbergPresentationStatement` (universe parameter `u`): Steinberg's
  presentation of the rational points (*Lectures on Chevalley Groups*, Chapter 6, Theorem 8);
- `PinnedFullSteinbergUniversalStatement` (universe parameters `w` and `u`): Steinberg's
  universality theorem (Chapter 7, Theorem 10);
- `PinnedFullSteinbergKernelSymbolStatement` (universe parameter `u`): a homomorphism from the
  kernel of the projection to Milnor \(K_2\) with prescribed values
  \(\{a,b\}^{Q(\alpha^\vee)}\) on the torus defects, for a Weyl-invariant quadratic form \(Q\)
  (Matsumoto 1969, Corollary 5.11, and Brylinski–Deligne (11.1.4)–(11.1.5)).

The root system of the group may be reducible, with components of rank one next to components
of higher rank, and it may be empty. Steinberg and Matsumoto state their theorems for an
indecomposable root system; the section [Reducible root systems](#reducible-root-systems)
explains how the three propositions follow from the indecomposable cases. The module states
the propositions and does not prove them.

## Common setting

Each proposition quantifies over a field `k : Type u`, a group scheme `G` over `Spec k` with
affine structure map, and a split pinning `p` of `G`, and assumes `IsSimplyConnected G`, which
includes semisimplicity. Its conclusion holds for every integral `ChevalleyLieData` `D` on the
based root datum of `p` and every Chevalley model `M` of `D` over `k`.

The objects come from `Langlands.Covering.BrylinskiDeligne.FullSteinbergGroup`,
`Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergProjection`,
`Langlands.Covering.BrylinskiDeligne.QuadraticForm`, `Langlands.KTheory.MilnorK2` and
`Langlands.GroupTheory.UniversalCentralExtension`. None of them is redefined here.

**The full Steinberg group.** `FullSteinbergGroup k (chevalleySteinbergData D .atLeastTwo)`
has generators \(x_\alpha(t)\) (`FullSteinbergGroup.rootGenerator`) for the roots \(\alpha\) of
`p` and \(t\in k\), subject to

- (A) \(x_\alpha(s)\,x_\alpha(t)=x_\alpha(s+t)\);
- (B) for roots \(\alpha,\beta\) with \(\alpha+\beta\ne 0\), the commutator
  \((x_\alpha(t),x_\beta(u))\) is the product of the \(x_{i\alpha+j\beta}(c_{ij}t^iu^j)\) over
  the roots \(i\alpha+j\beta\) with \(i,j\) positive integers, with the structure constants of
  `D`; for roots in different components of the root system the product is empty;
- (B′) \(w_\alpha(a)\,x_\alpha(u)\,w_\alpha(-a)=x_{-\alpha}(-a^{-2}u)\) for \(a\in k^\times\),
  where \(w_\alpha(a)=x_\alpha(a)\,x_{-\alpha}(-a^{-1})\,x_\alpha(a)\).

The rank argument `.atLeastTwo` only fixes the presentation data from which the relations are
read; the full Steinberg group imposes the relations of both rank branches. The full
torus-defect quotient `FullTorusDefectQuotient k (chevalleySteinbergData D .atLeastTwo)` adds

- (C) \(h_\alpha(a)\,h_\alpha(b)=h_\alpha(ab)\), where \(h_\alpha(a)=w_\alpha(a)\,w_\alpha(-1)\).

The torus defect \(d_\alpha(a,b)=h_\alpha(a)\,h_\alpha(b)\,h_\alpha(ab)^{-1}\) is
`FullSteinbergGroup.torusDefect _ α a b`. See [FullSteinbergGroup](FullSteinbergGroup.md).

**The projections.** `pinnedFullSteinbergProjection p M` sends \(x_\alpha(t)\) to the signed
root point `pinnedSteinbergRoot p M α t` of \(G(k)\) (`rationalPoints G`), and
`pinnedFullTorusDefectProjection p M` is the induced homomorphism on the full torus-defect
quotient. Every torus defect lies in the kernel of the projection
(`pinnedFullSteinbergProjection_torusDefect`); the third proposition uses this membership to
regard \(d_\alpha(a,b)\) as an element of the kernel. See
[PinnedFullSteinbergProjection](PinnedFullSteinbergProjection.md).

## The three propositions

**Presentation.** `PinnedFullSteinbergPresentationStatement` says that
`pinnedFullTorusDefectProjection p M` is bijective, over every field: relations (A), (B), (B′)
and (C) present \(G(k)\) on the signed root points. For an orthogonally indecomposable root
system this is Steinberg's Theorem 8, which has no hypothesis on the field. By part (a) the
relations (R) of Chapter 3 follow from (A) and (B) in rank at least two, and from (A) and (B′)
in rank one; in rank at least two (B′) is among them, being Lemma 37(a) for \(\beta=\alpha\)
(printed p. 44, PDF p. 57). By part (b), adding (C) gives a complete set of relations for the
universal Chevalley group. For a split semisimple group, simple connectedness means that the
coroots span the cocharacter lattice, so that the characters are all the weights; this is the
lattice \(L_1\) of Steinberg's universal group (Chapter 3, printed pp. 29–30).

**Universality.** `PinnedFullSteinbergUniversalStatement` assumes

```
Infinite k ∨ (4 < Nat.card k ∧ (Nat.card k ≠ 9 ∨
  ∀ a ∈ p.base.support, ∃ b ∈ p.base.support, b ≠ a ∧ p.rootDatum.pairing a b ≠ 0))
```

and concludes `IsUniversalCentralExtension.{w} (pinnedFullSteinbergProjection p M)`: the
projection is surjective with central kernel, and for every group `H : Type w` and every
central extension \(q:H\to G(k)\) exactly one homomorphism \(f\) from the full Steinberg group
to `H` satisfies \(q\circ f\) equal to the projection. For distinct simple roots \(a,b\) the
pairing \(\langle a,b^\vee\rangle\) vanishes exactly when \(a\) and \(b\) are not joined in the
Dynkin diagram, and the components of the root system correspond to the connected components of
the diagram. So the last disjunct says that no simple root is orthogonal to all other simple
roots, that is, the root system has no component of type \(A_1\), and the hypothesis is that
\(k\) is infinite, or finite with more than four elements, and not with nine elements when some
component has type \(A_1\). The disjunction with `Infinite k` is needed because `Nat.card` is
\(0\) on an infinite type. For an indecomposable root system this is Steinberg's Theorem 10,
which assumes \(|k|>4\) and, in rank one, \(|k|\ne 9\); the remark after it names
\(\mathrm{SL}_2(4)\) and \(\mathrm{SL}_2(9)\) as exceptions. The universe `w` of the competing
middle groups is independent of the universe `u` of the field: Steinberg's theorem does not
depend on universes.

**Kernel symbol.** `PinnedFullSteinbergKernelSymbolStatement` says that for every
`Q : WeylInvariantQuadraticForm p`, an integral quadratic form `Q.form` on the cocharacter
lattice of the pinned torus that is invariant under the Weyl group, there is a homomorphism
\(\varphi\) from the kernel of `pinnedFullSteinbergProjection p M` to `MilnorK2 k` with

\[
\varphi\bigl(d_\alpha(a,b)\bigr)=\{a,b\}^{Q(\alpha^\vee)}
\]

for every root \(\alpha\) of `p` and all \(a,b\in k^\times\), where \(\alpha^\vee\) is
`p.rootDatum.coroot α` and \(\{a,b\}\) is `MilnorK2.symbol k a b`. It holds over every field.

*Infinite fields, indecomposable root system.* Matsumoto's cocycle at a root \(\alpha\) is
\(c_\alpha(s,t)=h_\alpha(s)h_\alpha(t)h_\alpha(st)^{-1}\) (printed pp. 25–26), the torus defect
\(d_\alpha(s,t)\). Over an infinite field, Corollary 5.11 identifies the kernel of Steinberg's
group onto \(G(k)\) with the abelian group \(S(k)\) (symplectic type, including \(A_1\)) or
\(S^0(k)\) (otherwise) generated by symbols \(c(x,y)\) subject to (S1)–(S3), respectively
(S°1)–(S°3), the symbol \(c\) being the cocycle at a long simple root. Milnor's symbols satisfy
(S°1)–(S°3) (bimultiplicativity and \(\{x,1-x\}=1\)), hence also (S1)–(S3) by Matsumoto's
Lemma 5.6, so \(c(x,y)\mapsto\{x,y\}\) defines a homomorphism \(\psi\) from the kernel to
`MilnorK2 k`. By Lemma 5.8(a) and its proof (printed pp. 29–30), the cocycle \(c_\beta\) at a
root \(\beta\) is \(c\) or \(\check c(x,y)=c(y,x)^{-1}\) when \(\beta\) is long, and
\(c^\natural(x,y)=c(x,y^2)\) or \(c^3\) (type \(G_2\)) when \(\beta\) is short. Since
\(\{y,x\}^{-1}=\{x,y\}\) (Milnor, printed pp. 94–95), \(\psi(d_\beta(a,b))=\{a,b\}^{r_\beta}\),
where \(r_\beta\) is \(1\) for long roots and the squared length ratio \(2\) or \(3\) for short
roots. On the other side, Weyl invariance of \(Q\) under the reflection in \(\alpha\) gives
\(B(y,\alpha^\vee)=Q(\alpha^\vee)\langle\alpha,y\rangle\) for the bilinear form \(B\) of \(Q\);
with \(y=\beta^\vee\) and the symmetric identity this gives
\(Q(\alpha^\vee)\langle\alpha,\beta^\vee\rangle=Q(\beta^\vee)\langle\beta,\alpha^\vee\rangle\),
so \(Q(\beta^\vee)=r_\beta\,Q(\alpha^\vee)\) for a long root \(\alpha\). Hence
\(\varphi=\psi^{Q(\alpha^\vee)}\), for a long root \(\alpha\), has the displayed values.

*Finite fields.* Milnor \(K_2\) of a finite field is trivial (Milnor, Corollary 9.13, for the
group \(K_2\) that Theorem 11.1 presents by the symbol relations defining `MilnorK2`), so the
trivial homomorphism has the required values.

*The Brylinski–Deligne cocycle.* For \(\mathrm{SL}_2\) with root \(\alpha_+\) and an extension
\(E\) by \(K_2\) defined by a quadratic form \(Q\), Brylinski–Deligne lift
\(n=e_+e_-e_+\in N_1\) to \(\tilde n=\tilde e_+\tilde e_-\tilde e_+\), with \(\tilde u\) the unique
lift over the unipotent subgroups, put \(s[n](h)=(hn)^\sim\tilde n^{-1}\) on the torus and define
Steinberg's cocycle \(c\) by \(s[n](h_1)s[n](h_2)=s[n](h_1h_2)\,c(h_1,h_2)\) (11.1.4); then
\(c(\alpha_+^\vee(a),\alpha_+^\vee(b))=Q(\alpha_+^\vee)\{a,b\}\), written additively (11.1.5). In
Steinberg's notation, writing "image" for the image under \(x_{\pm\alpha}(t)\mapsto\tilde u\) for the
corresponding root points \(u\), \(\tilde n\) is the image of
\(w_\alpha(t)=x_\alpha(t)x_{-\alpha}(-t^{-1})x_\alpha(t)\) (the triples (11.1.1)), and for \(n\) the image of \(w_\alpha(1)\) one has
\(\alpha^\vee(a)\,n\) the image of \(w_\alpha(a)\), so \(s[n](\alpha^\vee(a))\) is the image of
\(w_\alpha(a)w_\alpha(1)^{-1}=w_\alpha(a)w_\alpha(-1)=h_\alpha(a)\). As \(c\) is central,
\(c(\alpha^\vee(a),\alpha^\vee(b))\) is the image of
\(h_\alpha(a)h_\alpha(b)h_\alpha(ab)^{-1}=d_\alpha(a,b)\), and (11.1.5) is the displayed formula.
Since the proposition only asserts that some \(\varphi\) exists, the opposite sign convention
for symbols, \(\{b,a\}=\{a,b\}^{-1}\), would give the same proposition: compose with inversion
on the abelian group `MilnorK2 k`.

## Reducible root systems

Let the simple roots split into the components \(\Delta_1,\dots,\Delta_m\) of the Dynkin
diagram, with root systems \(\Sigma_1,\dots,\Sigma_m\). For roots in different components no
positive combination is a root, so relation (B) makes their root generators commute, and the
full Steinberg group is the direct product of the full Steinberg groups of the \(\Sigma_i\).
Each of these is Steinberg's group of Theorem 10 for \(\Sigma_i\): (A) and (B) in rank at least
two, where (B′) follows by Theorem 8(a), and (A) and (B′) in rank one, where (B) only says that
\(x_\alpha(t)\) and \(x_\alpha(u)\) commute. The relations (C) are also imposed root by root,
and the universal Chevalley group of \(\Sigma\) is the direct product of those of the
\(\Sigma_i\) (Steinberg, Chapter 3, the exercise on printed p. 30), so the presentation for
\(\Sigma\) is the product of the presentations for the \(\Sigma_i\). The empty root system is
included: the full Steinberg group, the quotient and \(G(k)\) are trivial.

A finite product of universal central extensions \(E_i\to G_i\) is a universal central
extension of \(\prod G_i\). Each \(E_i\) is perfect (Steinberg, Chapter 7, (ii), printed
p. 47), hence so is \(\prod E_i\), and the product of the projections is a central extension.
Given a central extension \(q:H\to\prod G_i\), each \(E_i\) lifts to the pullback of \(q\) along
the inclusion of \(G_i\), a central extension of \(G_i\); the commutator of the lifts of elements
of \(E_i\) and \(E_j\), \(i\ne j\), lies in the kernel of \(q\), hence is central and
multiplicative in each argument, and so trivial because \(E_i\) is perfect. The lifts therefore
combine into a lift of the product, unique because \(\prod E_i\) is perfect. The field
hypothesis of the second proposition is Steinberg's hypothesis for every component.

The kernel of the projection is the product of the kernels for the components, and each torus
defect \(d_\alpha(a,b)\) lies in the factor of the component of \(\alpha\). The restriction of
\(Q\) to the coroots of one component is invariant under its Weyl group, so the homomorphisms of
the components combine into one homomorphism on the product of the kernels, the product of
their values, with the displayed values.

## Sources

- R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  registered as `steinberg-2016-lectures-chevalley-groups`, PDF SHA-256
  `e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`; the PDF page is the
  printed page plus 13.
  - Chapter 3, printed pp. 29–30 (PDF pp. 42–43): the lattices \(L_0\subseteq L_V\subseteq
    L_1\), the universal group, and the exercise on printed p. 30 (PDF p. 43): a Chevalley
    group is universal exactly when the subgroups of the irreducible components are, and is
    then their direct product.
  - Chapter 6, printed p. 43 (PDF p. 56): the relations (A), (B), (B′) and (C), and Theorem 8
    for an orthogonally indecomposable root system; Lemma 37(a) and the proof of Theorem 8(a),
    printed p. 44 (PDF p. 57).
  - Chapter 7, printed pp. 47–48 (PDF pp. 60–61): central and universal central extensions,
    and (ii), perfectness of a universal central extension.
  - Chapter 7, Theorem 10, printed p. 49 (PDF p. 62), and the remark after it, printed
    pp. 49–50 (PDF pp. 62–63).
- H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples déployés*,
  Ann. Sci. École Norm. Sup. (4) 2 (1969), §5, registered as
  `matsumoto-1969-sous-groupes-arithmetiques`, PDF SHA-256
  `4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`; the PDF page is the
  printed page plus one: the cocycle \(c_\alpha\), printed pp. 25–26 (PDF pp. 26–27);
  Lemma 5.6, printed p. 28 (PDF p. 29); Lemma 5.8(a) and its proof, printed pp. 29–30 (PDF
  pp. 30–31); Theorem 5.10 and Corollary 5.11, printed pp. 30–31 (PDF pp. 31–32).
- J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by \(K_2\)*,
  Publ. Math. IHÉS 94 (2001), §11.1, (11.1.1)–(11.1.5), printed pp. 72–73 (PDF pp. 68–69),
  registered as `brylinski-deligne-2001-central-extensions`, SHA-256
  `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`.
- J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971),
  registered as `milnor-1971-introduction-algebraic-k-theory`, SHA-256
  `cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`: Corollary 9.13, printed
  p. 78 (PDF p. 82); Theorem 11.1, printed p. 93 (PDF p. 97); skew-symmetry of Steinberg
  symbols, printed pp. 94–95 (PDF pp. 98–99).
