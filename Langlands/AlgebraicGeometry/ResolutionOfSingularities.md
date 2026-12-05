# Resolution of singularities over the complex numbers

The module `Langlands.AlgebraicGeometry.ResolutionOfSingularities` contains one
proposition-valued definition and no theorems:
`ResolutionOfSingularitiesStatement`. It is the part of Hironaka's resolution of
singularities, in the form of Kollár's Theorem 36 (Resolution of singularities, III),
that concerns one scheme of finite type over \(\mathbf C\). This file states it and
does not prove it.

## The statement

For every `P : Over (Spec (.of ℂ))` with `LocallyOfFiniteType P.hom` and
`QuasiCompact P.hom`, that is, every scheme \(P\) of finite type over \(\mathbf C\),
there are

- `P' : Over (Spec (.of ℂ))` with `Smooth P'.hom`, a scheme \(P'\) smooth over
  \(\mathbf C\), and
- a morphism `π : P' ⟶ P` over \(\mathbf C\) with `IsProper π.left`,

such that for every open subscheme `U : P.left.Opens` with `Smooth (U.ι ≫ P.hom)`,
that is, every open \(U \subseteq P\) that is smooth over \(\mathbf C\):

1. the restriction `π.left ∣_ U`, the morphism
   \(\pi^{-1}(U) \to U\), is an isomorphism (`IsIso`);
2. if \(U\) is dense in \(P\), then \(\pi^{-1}(U)\) is dense in \(P'\).

## Comparison with Kollár's Theorem 36

Kollár's Theorem 36 (p. 25) gives, for every scheme \(X\) of finite type over a field
of characteristic zero, a blow-up sequence
\(\Pi : X_r \to X_{r-1} \to \dots \to X_0 = X\) (Definition 29, p. 21: each step
is the blow-up of a closed subscheme, Notation 19, p. 17) such that

1. \(X_r\) is smooth;
2. \(\Pi : X_r \to X\) is an isomorphism over the smooth locus \(X^{\mathrm{ns}}\);
3. \(\Pi^{-1}(\operatorname{Sing} X)\) is a divisor with simple normal crossings;
4. the sequence is functorial for smooth morphisms and changes of fields.

The Lean statement takes the field to be \(\mathbf C\), keeps only the last scheme
\(P' = X_r\) and the composite \(\pi = \Pi\), and draws the following consequences of
(1)–(3). Functoriality (4) and the blow-up structure of \(\Pi\) are not part of it.

- `Smooth P'.hom` is condition (1).
- `IsProper π.left`: a blow-up \(B_Z X \to X\) of a closed subscheme of a
  Noetherian scheme is projective (Hartshorne II.7, cited by Kollár in Notation 19),
  hence proper, and composites of proper morphisms are proper.
- Clause 1 follows from condition (2). An open \(U\) that is smooth over \(\mathbf C\)
  consists of smooth points, so \(U \subseteq X^{\mathrm{ns}}\), and the restriction of
  an isomorphism over \(X^{\mathrm{ns}}\) to the open \(U\) is an isomorphism over \(U\).
  Since \(X^{\mathrm{ns}}\) is the union of the opens smooth over \(\mathbf C\), clause 1
  for all such \(U\) is equivalent to condition (2).
- Clause 2 follows from conditions (2) and (3). A divisor on the smooth scheme
  \(X_r\) contains no irreducible component of \(X_r\), so its support is nowhere
  dense, and by (3) the open set \(\Pi^{-1}(X^{\mathrm{ns}})\) is dense in \(X_r\). If
  \(U \subseteq X^{\mathrm{ns}}\) is dense in \(X\), it is dense in \(X^{\mathrm{ns}}\).
  By (2), \(\Pi\) restricts to a homeomorphism
  \(\Pi^{-1}(X^{\mathrm{ns}}) \to X^{\mathrm{ns}}\), so \(\Pi^{-1}(U)\) is dense in
  \(\Pi^{-1}(X^{\mathrm{ns}})\) and therefore in \(X_r\).

The smooth locus is not named in the Lean statement: clause 1 quantifies over the open
subschemes smooth over \(\mathbf C\) instead, which avoids a separate definition of
\(X^{\mathrm{ns}}\). Kollár states Theorem 36 for all schemes of finite type, and the
Lean statement does the same, without a reducedness hypothesis on \(P\).

## Source

- Kollár, *Resolution of singularities – Seattle lecture*, arXiv:math/0508332v3:
  literature ID `kollar-resolution-seattle-arxiv-math-0508332v3`, SHA-256
  `b4d7f612cab880d7b7ad5e805ec386f99a3d604944648d6bd11c2a850e97b537`.
  Theorem 36 (Resolution of singularities, III) is on p. 25, Definition 29
  (blow-up sequences) on p. 21 and Notation 19 (blow-ups) on p. 17. The printed page
  numbers equal the PDF page numbers.
