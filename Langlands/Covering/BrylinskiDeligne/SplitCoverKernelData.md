# Kernel data for the Steinberg group of a simple simply connected derived cover

Let \(G\) be a pinned split connected reductive group over a field \(k\), with
pinned maximal torus \(T\) and pinning `p : SplitPinning G`. Write
\(C\to D\to G\) for the simply connected cover of the derived group followed by
its inclusion (`IsSimplyConnectedDerivedCover d π`), and fix a compatible based
pinning `q : p.DerivedCoverPinning d π h` of \(C\), whose torus is identified
with the preimage of \(T\). Fix Chevalley Lie data `CD` and a Chevalley model
`M` of `q.pinning`, and write \(\mathrm{pr}:\mathrm{St}\to C(k)\) for the
projection `pinnedSteinbergProjection q.pinning M r` from the Steinberg group of
rank `r`.

The module `Langlands.Covering.BrylinskiDeligne.SplitCoverSteinbergRootData`
builds a central extension of \(C(k)\) by Milnor \(K_2(k)\) from a structure
`KernelData q M r Q`, for a Weyl-invariant quadratic form \(Q\) on the
cocharacters of \(T\). Its fields are the universality of \(\mathrm{pr}\), a
homomorphism \(\phi:\ker\mathrm{pr}\to K_2(k)\) with
\[ \phi\bigl(d_a(x,y)\bigr)=\{x,y\}^{Q(\alpha_G^\vee)}
   \qquad\text{for every root } a \text{ of } C, \]
where \(d_a(x,y)=h_a(x)h_a(y)h_a(xy)^{-1}\) is the torus defect and
\(\alpha_G^\vee\) is the coroot of \(G\) with index `q.indexEquiv a`, and the
injectivity of the projection from the quotient of \(\mathrm{St}\) by its torus
defects. This module constructs such a structure when the root system of \(C\)
is irreducible. The presentation, universality and Matsumoto comparisons of
the pinned Steinberg group enter as hypotheses, in the form of the
propositions

- `PinnedHigherRankSteinbergPresentationStatement`,
- `PinnedHigherRankSteinbergUniversalStatement`,
- `PinnedHigherRankMatsumotoKernelStatement`,
- `PinnedRankOneSteinbergStatement`.

This module does not prove these propositions.

## The pulled-back form

`coverCocharacterMap q` is the \(\mathbb Z\)-linear map from the cocharacters of
the torus of \(C\) to those of \(T\) given by postcomposition with the torus
map of the cover, the isomorphism `q.torusIso` followed by
`(p.derivedCoverChoice d π h).scToTorus`; `coverCocharacterMap_apply` states
this formula.

- `coverCocharacterMap_coroot`: it carries the coroot \(a^\vee\) of \(C\) to the
  coroot \(\alpha_G^\vee\) of \(G\) (the coroot field `q.coroot_eq`).
- `root'_coverCocharacterMap`: for a cocharacter \(\nu\) of the torus of \(C\),
  \(\langle\alpha_G,\iota\circ\nu\rangle=\langle a,\nu\rangle\), where \(\iota\)
  is the torus map from the torus of \(C\) to \(T\), so that \(\iota\circ\nu\) is
  the image of \(\nu\). Each pairing \(\langle\chi,\mu\rangle\) is the
  endomorphism \(\chi\circ\mu\) of \(\mathbb G_m\) read as an integer
  (`latticePairing_apply`, through the field `isRootDatum` of each pinning),
  and the root field `q.root_eq` says that \(\alpha_G\circ\iota=a\); hence both
  sides are the integer of \(\alpha_G\circ\iota\circ\nu=a\circ\nu\).
- `coverCocharacterMap_coreflection`: hence the map intertwines the
  coreflections \(\nu\mapsto\nu-\langle a,\nu\rangle a^\vee\) and
  \(\mu\mapsto\mu-\langle\alpha_G,\mu\rangle\alpha_G^\vee\).

`coverForm q Q` is \(Q\) composed with this map, as a
`WeylInvariantQuadraticForm q.pinning`. It is Weyl-invariant because
invariance is equivalent to invariance under each coreflection
(`isWeylInvariant_iff_coreflection`), and the map intertwines the
coreflections. `coverForm_coroot` gives its value at a coroot of \(C\):
\(Q(\alpha_G^\vee)\).

## The kernel homomorphism

`exists_kernelSymbol` assumes that \(\mathrm{pr}\) is a universal central
extension, that the Cartan matrix of `q.pinning` is indecomposable, that some
unit \(v\) has \(v^2\ne1\), and a Matsumoto comparison
`SteinbergGroup.HasMatsumotoKernel` for \(\mathrm{pr}\) at the long simple roots
(the simple roots \(a\) with \(|\langle b,a^\vee\rangle|\le|\langle a,b^\vee\rangle|\) for every
root \(b\)), with a coefficient map \(c\) into a commutative group and a
homomorphism to \(K_2(k)\) sending \(c(x,y)\) to \(\{x,y\}\). It concludes that
some \(\phi:\ker\mathrm{pr}\to K_2(k)\) satisfies
\(\phi(d_a(x,y))=\{x,y\}^{Q(\alpha_G^\vee)}\) for every root \(a\). The proof
applies `PinnedSteinbergDefect.exists_normalized_kernelHom` to the form
`coverForm q Q` on the cocharacters of \(C\), which gives the formula with
exponent `(coverForm q Q).form` at \(a^\vee\), and rewrites the exponent by
`coverForm_coroot`.

`exists_unit_sq_ne_one_of_infinite`: over an infinite field some element
\(x\) lies outside \(\{0,1,-1\}\), and then \(x^2\ne1\).
`isIndecomposable_of_card_eq_one`: a square matrix indexed by a type with one
element is indecomposable, since that type cannot be split as a sum of two
nonempty parts.

## Rank at least two

`nonempty_kernelData_atLeastTwo` assumes the three higher-rank propositions,
that the Cartan matrix of `q.pinning` is indecomposable with at least two
simple roots, and that \(k\) is infinite or finite with more than four
elements. \(C\) is simply connected
(`IsSimplyConnectedCover.isSimplyConnected`). The universality
proposition gives `universal`, and the first half of the presentation
proposition gives `torusDefect_injective`.

- Over an infinite field the Matsumoto kernel proposition gives the comparison
  at the long simple roots. When the Cartan matrix is of type \(C_n\) with
  \(n\ge2\), its coefficient is the symplectic Steinberg symbol
  `SymplecticSteinbergK2.symbol`, which `SymplecticSteinbergK2.toMilnorK2`
  sends to the Milnor symbol (`toMilnorK2_symbol`). Otherwise the coefficient
  is the Milnor symbol itself and the homomorphism is the identity.
  `exists_kernelSymbol` then gives \(\phi\).
- Over a finite field \(\phi\) is the trivial homomorphism. Every element of
  \(K_2(k)\) is \(1\) (`MilnorK2.eq_one_of_finite`), so both sides of the
  formula are \(1\).

## Rank one

`nonempty_kernelData_one` assumes `PinnedRankOneSteinbergStatement`, that
`q.pinning` has exactly one simple root, and that \(k\) is infinite or finite
with more than four elements and not nine. That proposition gives the
bijectivity of the torus-defect projection, a Matsumoto comparison at the
simple root with the symplectic Steinberg symbol, and, under the condition on
\(k\), universality. The comparison restricts to the long simple roots, a
subset of the simple roots, and the Cartan matrix is indecomposable by
`isIndecomposable_of_card_eq_one`. Over an infinite field
`exists_kernelSymbol` gives \(\phi\); over a finite field \(\phi\) is trivial
as above.

`KernelData.ofAtLeastTwo` and `KernelData.ofOne` choose such data
(`Classical.choice`).

## Relation to the sources

Steinberg's Chapter 7, Theorem 10 shows that for an indecomposable root
system and \(|k|>4\), with \(|k|\ne9\) in rank one, the group defined by
Steinberg's relations (A) and (B), together with (B′) in rank one, is a
universal central extension of the universal Chevalley group, which is defined
by these relations and (C). Matsumoto's
Theorem 5.10 and Corollary 5.11 identify, over an infinite field, the kernel
of this extension with the abelian group generated by symbols \(c(x,y)\):
the group \(S(k)\) of the relations (S1)–(S3) when the group is of symplectic
type, and the group \(S^0(k)\) of the bilinear Steinberg symbols otherwise.
The identification sends \(c(s,t)\) to the cocycle
\(h_\alpha(s)h_\alpha(t)h_\alpha(st)^{-1}\) at a long simple root
\(\alpha\). Matsumoto's Lemma 5.4 compares the cocycles of different roots;
the passage from the long simple roots to every root, with the exponent
\(Q(\alpha^\vee)\), is `PinnedSteinbergDefect.exists_normalized_kernelHom`.
For \(G\cong\mathrm{SL}(2)\) and the central extension by \(K_2\) defined by
\(Q\), Brylinski–Deligne, (11.1.4)–(11.1.5), compute Steinberg's cocycle on
the torus as \(c(\alpha_+^\vee(a),\alpha_+^\vee(b))=Q(\alpha_+^\vee)\{a,b\}\),
with \(K_2\) written additively. The field `symbol_torusDefect` asks for the
same formula, written multiplicatively, at the torus of every root of \(C\),
with the exponent taken at the matched coroot of \(G\). Over a finite field
\(K_2\) is trivial (Milnor, Corollary 9.13), so no symbol computation is
needed there.

The finite-field and rank conditions of these theorems are the hypotheses of
`nonempty_kernelData_atLeastTwo` and `nonempty_kernelData_one`. Covers whose
root system is reducible, and the small fields excluded above, are outside
this module.

## Sources

- R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture
  Series 66 (2016), Chapter 7, Theorem 10, printed p. 49 (PDF p. 62), and the
  remark after it, printed pp. 49–50 (PDF pp. 62–63).
  `steinberg-2016-lectures-chevalley-groups`, SHA-256
  `e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.
- H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes
  semi-simples déployés*, Ann. Sci. École Norm. Sup. (4) 2 (1969), §5:
  Lemma 5.4, printed p. 26 (PDF p. 27); Theorem 5.10 and Corollary 5.11,
  printed pp. 30–31 (PDF pp. 31–32).
  `matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
  `4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.
- J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
  \(K_2\)*, Publ. Math. IHÉS 94 (2001), (11.1.4)–(11.1.5), printed p. 73
  (PDF p. 69). `brylinski-deligne-2001-central-extensions`, SHA-256
  `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`.
- J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
  Studies 72 (1971), Corollary 9.13, printed p. 78 (PDF p. 82).
  `milnor-1971-introduction-algebraic-k-theory`, SHA-256
  `cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
