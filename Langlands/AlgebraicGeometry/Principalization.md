# Principalization of ideals over the complex numbers, in the form of supports

The module `Langlands.AlgebraicGeometry.Principalization` contains one
proposition-valued definition and no theorems: `PrincipalizationStatement`. It is the
consequence of Kollár's Theorem 35 (Principalization, IV) for a smooth scheme of finite
type over \(\mathbf C\) and an empty divisor \(E\), stated through the open complement
of the cosupport of the ideal. This file states it and does not prove it.

## The statement

Let `Y : Over (Spec (.of ℂ))` satisfy `Smooth Y.hom` and `QuasiCompact Y.hom`, so
\(Y\) is a smooth scheme of finite type over \(\mathbf C\), and let `V : Y.left.Opens`
be an open subscheme with `Dense (V : Set Y.left)`. Then there are

- `R : Over (Spec (.of ℂ))` with `Smooth R.hom`, and
- a morphism `π : R ⟶ Y` over \(\mathbf C\) with `IsProper π.left`,

such that

1. the restriction `π.left ∣_ V`, the morphism \(\pi^{-1}(V) \to V\), is an
   isomorphism (`IsIso`);
2. `IsStrictNormalCrossingsComplement` holds for the inclusion of \(\pi^{-1}(V)\) into
   \(R\), written `Over.homMk (π.left ⁻¹ᵁ V).ι rfl` from
   `Over.mk ((π.left ⁻¹ᵁ V).ι ≫ R.hom)` to `R`. By the definition of that predicate in
   `Langlands.AlgebraicGeometry.NormalCrossingsComplement`, every point of \(R\) has
   an open neighbourhood \(W\) with functions \(v_1, \dots, v_n\) defining an étale
   morphism \(W \to \mathbf A^n_{\mathbf C}\) such that
   \(W \cap \pi^{-1}(V) = D\bigl(\prod_{i \in s} v_i\bigr)\) for some set \(s\) of
   indices: \(R \setminus \pi^{-1}(V)\) is a strict normal crossings divisor.

## Comparison with Kollár's Theorem 35

Kollár's Theorem 35 (pp. 24–25) applies to triples \((X, I, E)\) where \(X\) is a
smooth scheme of finite type over a field of characteristic zero, \(I \subseteq
\mathcal O_X\) is an ideal sheaf that is not zero on any irreducible component of
\(X\), and \(E\) is a simple normal crossing divisor. It gives a blow-up sequence
\(\Pi : X_r \to \dots \to X_0 = X\) such that

1. all centres of the blow-ups are smooth and have simple normal crossings with \(E\);
2. the pull-back \(\Pi^* I \subseteq \mathcal O_{X_r}\) is the ideal sheaf of a simple
   normal crossing divisor;
3. \(\Pi : X_r \to X\) is an isomorphism over \(X \setminus \operatorname{cosupp} I\);
4. the sequence commutes with smooth morphisms and with change of fields;
5. it commutes with closed embeddings when \(E = \emptyset\).

The Lean statement takes the field to be \(\mathbf C\) and \(E = \emptyset\), keeps
only \(R = X_r\) and \(\pi = \Pi\), and draws the following consequences.
Functoriality, conditions (4) and (5), and the scheme structure of
\(\Pi^* I\) are not part of it.

- **Ideals and open sets.** Given the dense open \(V\), let \(I\) be the ideal sheaf
  of the reduced closed subscheme \(Y \setminus V\), so
  \(\operatorname{cosupp} I = Y \setminus V\). Since \(Y\) is smooth, hence reduced,
  \(I\) is zero on an irreducible component \(C\) exactly when
  \(C \subseteq Y \setminus V\). So \(I\) is not zero on any irreducible component
  exactly when \(V\) meets every irreducible component, that is, when \(V\) is dense
  (\(Y\) is Noetherian and has finitely many components). Hence the hypothesis
  `Dense (V : Set Y.left)` is Kollár's hypothesis on \(I\).
- `Smooth R.hom`: by condition (1) every blow-up in the sequence is a smooth blow-up of
  a smooth scheme, and its result is smooth (Notation 19, p. 17).
- `IsProper π.left`: a blow-up of a closed subscheme of a Noetherian scheme is
  projective (Hartshorne II.7, cited in Notation 19), hence proper, and so is the
  composite.
- Clause 1 is condition (3), since \(X \setminus \operatorname{cosupp} I = V\).
- Clause 2 follows from condition (2). The support of the simple normal crossing
  divisor \(D\) with ideal sheaf \(\Pi^* I\) is
  \(V(\Pi^* I) = \Pi^{-1}(V(I)) = R \setminus \pi^{-1}(V)\). By Kollár's Definition 24
  (p. 18), each component \(E_i\) of \(D\) is smooth and, at every point \(x\), there
  are local coordinates \(z_1, \dots, z_n\) with \(E_i = (z_{c(i)} = 0)\) near \(x\)
  for the \(E_i\) through \(x\), with distinct indices \(c(i)\). So near \(x\) the
  reduced support of \(D\) is cut out by the product of these \(z_{c(i)}\), part of a
  regular system of parameters: it is a strict normal crossings divisor in the sense of
  the Stacks Project, Definition 41.21.1 (Tag 0BI9). The Markdown of
  `Langlands.AlgebraicGeometry.NormalCrossingsComplement` explains why, for an open
  immersion into a scheme of finite type over \(\mathbf C\), this is equivalent to
  `IsStrictNormalCrossingsComplement`: local coordinates at a closed point extend to
  functions on a neighbourhood that define an étale morphism to affine space.

## Sources

- Kollár, *Resolution of singularities – Seattle lecture*, arXiv:math/0508332v3:
  literature ID `kollar-resolution-seattle-arxiv-math-0508332v3`, SHA-256
  `b4d7f612cab880d7b7ad5e805ec386f99a3d604944648d6bd11c2a850e97b537`.
  Theorem 35 (Principalization, IV) is on pp. 24–25, Definition 24 (simple normal
  crossing divisor) on p. 18 and Notation 19 (blow-ups) on p. 17. The printed page
  numbers equal the PDF page numbers.
- Stacks Project: literature ID `stacks-strict-normal-crossings-0bi9-0bia-2026-12-04`,
  folder SHA-256
  `ea6c7d829ce067f2f67f7a7e1d70c7d66494fac3c1dfad563ad5bbae7205272b`; `0BI9.html`
  (SHA-256 `c0a0275a784f12543544eb4e4799985e939f7942f35fe63826a242fbb0663b56`) holds
  Definition 41.21.1, strict normal crossings divisors.
