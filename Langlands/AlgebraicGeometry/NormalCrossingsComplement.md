# Complements of strict normal crossings divisors and smooth compactifications

The module `Langlands.AlgebraicGeometry.NormalCrossingsComplement` contains
two proposition-valued definitions and no theorems:

- `IsStrictNormalCrossingsComplement j`, which says that a morphism
  \(j : X \to R\) of complex schemes is an open immersion whose image is the
  complement of a strict normal crossings divisor;
- `SmoothAffineNormalCrossingsCompactificationStatement`, which says that every
  smooth affine complex scheme has such an open immersion into a smooth proper
  complex scheme.

The second is a consequence of Hironaka's resolution of singularities. This
file states it and does not prove it.

## The predicate `IsStrictNormalCrossingsComplement`

Let `X R : Over (Spec (.of ℂ))` be complex schemes and `j : X ⟶ R` a morphism
over \(\mathbf C\). `IsStrictNormalCrossingsComplement j` holds when:

1. `j.left` is an open immersion. The Lean definition states this as an
   existential `∃ _ : IsOpenImmersion j.left, …`, so that the second clause can
   use the open image `j.left.opensRange`.
2. Every point \(r\) of \(R\) has data of the following kind: an open
   neighbourhood \(W\) of \(r\), a natural number \(n\), functions
   \(v_1, \dots, v_n \in \Gamma(W, \mathcal O_W)\) and a finite set
   \(s \subseteq \{1, \dots, n\}\). For these:
   - the morphism \((v_1, \dots, v_n) : W \to \mathbf A^n_{\mathbf C}\),
     `AffineSpace.homOfVector (W.ι ≫ R.hom) v`, is étale;
   - the inverse image of \(j(X)\) in \(W\) is the basic open set
     \(D\bigl(\prod_{i \in s} v_i\bigr)\), so
     \(W \cap j(X) = W \setminus \bigcup_{i \in s} V(v_i)\).

Zariski locally on \(R\), the closed complement \(D = R \setminus j(X)\) is
therefore the union of some of the coordinate hyperplanes \(V(v_i)\) of an
étale coordinate system. The set \(s\) may be empty, and then \(W\) lies in
\(j(X)\). The predicate concerns only the underlying closed set
\(D\), that is, \(D\) with its reduced structure. It forces \(R\) to be smooth
over \(\mathbf C\), since every point has a neighbourhood étale over an affine
space. It also forces \(j(X)\) to be dense in \(R\): each \(V(v_i)\) is étale
over a coordinate hyperplane of \(\mathbf A^n_{\mathbf C}\), so it is nowhere
dense in \(W\).

### Comparison with strict normal crossings divisors

Stacks Project, Definition 41.21.1 (Tag 0BI9), defines a strict normal
crossings divisor on a locally Noetherian scheme as an effective Cartier
divisor \(D\) such that, at every \(p \in D\), the local ring
\(\mathcal O_{R,p}\) is regular and \(D\) is cut out by \(x_1 \cdots x_r\) for
some regular system of parameters \(x_1, \dots, x_d\) and some
\(1 \le r \le d\). Kollár's Definition 24 (*Resolution of singularities –
Seattle lecture*) gives the same notion on a smooth variety in terms of local
coordinates at each point.

Let \(R\) be of finite type over \(\mathbf C\) and \(j\) an open immersion.
Then `IsStrictNormalCrossingsComplement j` holds exactly when \(R\) is smooth
over \(\mathbf C\) and the reduced closed complement \(D = R \setminus j(X)\) is
a strict normal crossings divisor in this sense. The Lean file does not prove
this equivalence. The argument runs as follows.

- Every point of \(R\) specializes to a closed point, and every open
  neighbourhood of that closed point contains the point. So the clause for all
  points of \(R\) follows from the clause for closed points.
- Suppose the predicate holds, and let \(x \in W\) be a closed point. Its
  residue field is \(\mathbf C\). Since \(W \to \mathbf A^n_{\mathbf C}\) is
  étale at \(x\), the differentials \(dv_i\) form a basis of
  \(\Omega_{W/\mathbf C} \otimes \kappa(x) \cong \mathfrak m_x/\mathfrak m_x^2\).
  So the functions \(v_i - v_i(x)\) form a regular system of parameters of
  \(\mathcal O_{R,x}\). For \(i \in s\) with \(v_i(x) \ne 0\), the function
  \(v_i\) is a unit at \(x\). Near \(x\), therefore, \(D\) is cut out by the
  product of the \(v_i\) with \(i \in s\) and \(v_i(x) = 0\), which are part of
  a regular system of parameters. At a point \(p \in D\) that generalizes
  \(x\), the factors vanishing at \(p\) remain part of a regular system of
  parameters of the localization \(\mathcal O_{R,p}\). This is because the
  quotient of \(\mathcal O_{R,x}\) by them is regular, and so are its
  localizations.
- Conversely, let \(D\) be a strict normal crossings divisor and \(x\) a closed
  point of \(R\). If \(x \notin D\), take étale coordinates on a neighbourhood
  of \(x\) that misses \(D\), and take \(s = \emptyset\). If \(x \in D\), take a
  regular system of parameters \(x_1, \dots, x_d\) at \(x\) with
  \(D = V(x_1 \cdots x_r)\) in \(\mathcal O_{R,x}\), and extend the \(x_i\) to
  functions on a neighbourhood \(W\). Their differentials at \(x\) form a basis
  of \(\Omega_{R/\mathbf C} \otimes \kappa(x)\), so
  \((x_1, \dots, x_d) : W \to \mathbf A^d_{\mathbf C}\) is étale at \(x\), and
  hence on a smaller \(W\). The closed sets \(D \cap W\) and
  \(V(x_1 \cdots x_r)\) have the same germ at \(x\), so they agree after a
  further shrinking of \(W\). Take \(s = \{1, \dots, r\}\).

Neither source phrases the condition through an étale morphism to affine
space. That form is used here because it is expressed directly through
Mathlib's `AffineSpace.homOfVector` and `Etale`. Because the coordinates are
regular functions on a Zariski open set, the predicate describes strict
normal crossings, not the weaker étale-local notion of normal crossings.
For example, let \(C \subset \mathbf P^2_{\mathbf C}\) be a nodal cubic
curve. For every Zariski open neighbourhood \(W\) of the node,
\(C \cap W\) is irreducible and singular at the node. If it were a union of
hyperplanes \(V(v_i)\), it would equal one of them, and each \(V(v_i)\) is
smooth.

## The statement `SmoothAffineNormalCrossingsCompactificationStatement`

For every `X : Over (Spec (.of ℂ))` with `Smooth X.hom` and `IsAffine X.left`,
there are `R : Over (Spec (.of ℂ))` with `Smooth R.hom` and `IsProper R.hom`,
and a morphism `j : X ⟶ R` over \(\mathbf C\), such that
`IsStrictNormalCrossingsComplement j` holds.

In words: every smooth affine complex scheme \(X\) is an open subscheme of a
smooth proper complex scheme \(R\) whose boundary \(R \setminus X\) is a strict
normal crossings divisor.

### Derivation from resolution of singularities

This is the classical consequence of Hironaka's theorem, used in SGA 1,
Exposé XII, proof of Théorème 5.1, step c). The Lean file states it and does
not prove it. In Kollár's formulation the derivation is as follows.

1. \(X\) is affine of finite type over \(\mathbf C\). Choose a closed immersion
   \(X \hookrightarrow \mathbf A^N_{\mathbf C} \subset \mathbf P^N_{\mathbf C}\),
   and let \(P\) be the reduced closure of \(X\) in
   \(\mathbf P^N_{\mathbf C}\). Then \(X = P \cap \mathbf A^N\) is a dense open
   subscheme of the projective scheme \(P\).
2. Kollár, Theorem 36 (Resolution of singularities, III), applied to \(P\),
   gives a sequence of blow-ups \(\Pi_1 : P' \to P\) with \(P'\) smooth. The
   map \(\Pi_1\) is an isomorphism over the smooth locus \(P^{\mathrm{ns}}\)
   of \(P\), which contains \(X\), and \(\Pi_1^{-1}(\operatorname{Sing} P)\)
   is a divisor. So the complement of \(\Pi_1^{-1}(X) \cong X\) in \(P'\) lies
   in the union of \(\Pi_1^{-1}(P^{\mathrm{ns}} \setminus X)\), which is
   nowhere dense in \(\Pi_1^{-1}(P^{\mathrm{ns}}) \cong P^{\mathrm{ns}}\), and
   the nowhere dense divisor \(\Pi_1^{-1}(\operatorname{Sing} P)\). Hence
   \(\Pi_1^{-1}(X)\) is dense in \(P'\).
3. Kollár, Theorem 35 (Principalization, IV), applies to the triple
   \((P', I, \emptyset)\), where \(I\) is the ideal sheaf of the reduced closed
   subscheme \(P' \setminus \Pi_1^{-1}(X)\). By step 2, \(I\) is not zero on any
   irreducible component. The theorem gives a sequence of smooth blow-ups
   \(\Pi_2 : R \to P'\). Here \(\Pi_2^{*} I\) is the ideal sheaf of a simple
   normal crossing divisor, and \(\Pi_2\) is an isomorphism over the
   complement \(\Pi_1^{-1}(X)\) of the cosupport of \(I\).
4. \(R\) is smooth, as obtained from a smooth scheme by blow-ups along smooth
   centres. It is projective over \(P\), hence projective and in particular
   proper over \(\mathbf C\). The open subscheme
   \(\Pi_2^{-1}\Pi_1^{-1}(X) \cong X\) is the complement of the support of a
   simple normal crossing divisor. With its reduced structure, that support is
   a strict normal crossings divisor. By the comparison above, the open
   immersion \(j : X \to R\) satisfies `IsStrictNormalCrossingsComplement j`.

The statement asks only for a proper \(R\), although the construction gives
a projective one. Properness is what the GAGA theorem for finite coverings,
SGA 1 XII Corollaire 4.6, requires, and it is expressed by Mathlib's
`IsProper`.

## Sources

- Kollár, *Resolution of singularities – Seattle lecture*,
  arXiv:math/0508332v3: literature ID
  `kollar-resolution-seattle-arxiv-math-0508332v3`, SHA-256
  `b4d7f612cab880d7b7ad5e805ec386f99a3d604944648d6bd11c2a850e97b537`.
  Definition 24 (simple normal crossing divisor) is on p. 18. Theorem 35
  (Principalization, IV) is on pp. 24–25, and Theorem 36 (Resolution of
  singularities, III) is on p. 25. The printed page numbers equal the PDF
  page numbers.
- Stacks Project: literature ID
  `stacks-strict-normal-crossings-0bi9-0bia-2026-12-04`, folder SHA-256
  `ea6c7d829ce067f2f67f7a7e1d70c7d66494fac3c1dfad563ad5bbae7205272b`.
  `0BI9.html` (SHA-256
  `c0a0275a784f12543544eb4e4799985e939f7942f35fe63826a242fbb0663b56`) holds
  Definition 41.21.1, strict normal crossings divisors. `0BIA.html`
  (SHA-256
  `e5d4994000a9a17ac2214d4b611ab3ba805379a8650266aa5e8495ced6e5e313`) holds
  Lemma 41.21.2, the characterization by regular intersections of the
  irreducible components.
- SGA 1, Exposé XII, proof of Théorème 5.1, step c), printed p. 253 (PDF
  p. 269): literature ID `sga1-arxiv-math-0206203v2`, SHA-256
  `8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`. There,
  resolution of singularities supplies a regular \(R\), projective over a
  projective compactification of the affine regular \(X\), with
  \(R \setminus X\) a normal crossings divisor.
