# Irreducible algebraic cuspidal submodules are finite vectors of their closures

`Langlands.Global.AdelicL2CuspidalAlgebraicRealizationStatement` concerns a connected
reductive group `G` over a number field `F`, the canonical quotient `[G]` with its
canonical measure, and the cuspidal subspace `S = canonicalFullAEL2CuspidalSubmodule`
of `L²([G])`. It says that every irreducible `(𝔤, K_∞) × G(𝔸_f)`-submodule `M` of the
smooth finite vectors of `S` is the space of finite vectors of an irreducible closed
invariant subspace of `L²([G])`, namely of its closure. This is the surjectivity in the
last assertion of Getz–Hahn, Theorem 6.5.3 (restated as Theorem 9.7.3): every cuspidal
automorphic representation is isomorphic to the finite vectors of a discrete cuspidal
automorphic representation.

## Hypotheses

The hypotheses on `G`, `rho`, `hPD` and `K` are those of
`Langlands.Global.AdelicL2CuspidalAlgebraicIrreducibilityStatement`:

- `G` is an affine group scheme of finite type over `Spec F`, connected reductive
  (`hG`), with structure morphism smooth of relative dimension `d` (`hsmooth`).
- `rho : MatrixRepresentation G (Fin N)` is a homomorphism of group schemes from `G` to
  `GL_N` with `0 < N`, and `IsClosedSubgroup rho` says that its underlying morphism of
  schemes is a closed immersion. The embedding `rho` and the integer `N` do not occur in
  the conclusion.
- `hPD : ParabolicDynamicStatement` is the explicit argument used by
  `canonicalFullAEL2CuspidalSubmodule` in the construction of the cuspidal subspace; the
  Library theorem `Langlands.GroupScheme.parabolicDynamic` proves it.
- `K` is a maximal compact subgroup of `G(𝔸_F)`
  (`AdelicGroupPoints.IsMaximalCompactSubgroup`), and `K_∞` is its archimedean part, the
  preimage of `K` under the inclusion `ofInfinite` of `G(F_∞)` into `G(𝔸_F)`.

`R = canonicalL2BoundedRightAction hG` is the right regular representation of `G(𝔸_F)`
on `E = L²([G])` by bounded operators, and `π` is its restriction to `G(F_∞)` along
`ofInfinite`. `smoothChartedSpace F G hsmooth` makes `G(F_∞)` a charted space modelled on
the real vector space `smoothModel F d`, and `I = 𝓘(ℝ, smoothModel F d)`. For `X` in
`smoothModel F d`, `lieDerivative I π X x` is the derivative at the identity, in the
direction `X`, of the orbit map `g ↦ π g x` (with Mathlib's convention that `mfderiv` is
zero where the map is not differentiable), and
`Langlands.Archimedean.smoothVectors I π` is the space of vectors whose orbit map is
smooth. `Fn = canonicalL2FiniteSubmodule hG K` is the space of finite vectors of
`L²([G])`: vectors whose `K_∞`-translates span a finite-dimensional space and which are
fixed by some open subgroup of `G(𝔸_f)`.

A subspace `M'` of `E`, not assumed closed, is called stable (`IsStable M'` in the
statement) when it is stable under `R(k)` for every `k ∈ K_∞`, under `R(l)` for every
`l ∈ G(𝔸_f)`, acting through `ofFinite`, and under `lieDerivative I π X` for every
`X ∈ smoothModel F d`. Since `M'` is a complex subspace, stability under the real Lie
derivatives is the same as stability under the complexified Lie algebra `𝔤`.

The subspace `M` satisfies:

- `M ≤ S ⊓ Fn ⊓ smoothVectors I π`: its vectors are cuspidal, finite and smooth;
- `M` is stable and `M ≠ ⊥`;
- every stable subspace `M' ≤ M` is `⊥` or `M`.

So `M` is an irreducible `(𝔤, K_∞) × G(𝔸_f)`-submodule of the smooth finite vectors of
`S`.

## Conclusion

Let `V = M.topologicalClosure` be the closure of `M` in `L²([G])`. Then

1. `V` is an irreducible closed invariant subspace
   (`Langlands.Analysis.IsIrreducibleSubrepresentation`) for the right regular
   representation `canonicalL2RightAction` of `G(𝔸_F)` on `L²([G])`;
2. `V ⊓ Fn = M`: the finite vectors of `V` are exactly the vectors of `M`.

Since `M ≤ S` and `S` is closed, `V ≤ S`, so `V` is a discrete cuspidal automorphic
representation in the sense of Getz and Hahn, and `M` is its space `V_fin` of finite
vectors.

## Source and derivation

Getz and Hahn, *An Introduction to Automorphic Representations* (2024), Theorem 6.5.3,
printed p. 169 (PDF p. 183), restated as Theorem 9.7.3, printed p. 265 (PDF p. 277), last
sentence: "The association of `(π, V_fin)` to `(π, V)` defines a bijection between
isomorphism classes of discrete cuspidal automorphic representations and isomorphism
classes of cuspidal automorphic representations." In this theorem both classes are
representations of `A_G\G(𝔸_F)` (printed p. 169). Here `A_G ≤ G(F_∞)` is the neutral
component of the real points of the greatest `ℚ`-split torus in `Res_{F/ℚ} Z_G` ((2.20),
printed p. 68, PDF p. 85), and `[G] = A_G G(F)\G(𝔸_F)` is the adelic quotient of (2.21),
printed p. 69 (PDF p. 86). The Lean quotient `CanonicalQuotient F G`, which carries
`canonicalMeasure F G` and the cuspidal subspace `S`, is this quotient
(`Langlands/Global/AdelicRestrictionSplitCentreCanonical.md`).

- A discrete cuspidal automorphic representation is an irreducible subrepresentation of
  `L²_cusp([G])` (printed p. 169).
- A cuspidal automorphic representation of `A_G\G(𝔸_F)` is an automorphic representation
  of `G(𝔸_F)` in the sense of Definition 6.5.2 (printed p. 168, PDF p. 182) that is
  isomorphic to a subquotient of `A_cusp^{A_G}`, the space of `A_G`-invariant cusp forms
  (printed p. 169).

Automorphic forms are taken in the smoothness convention of Borel and Jacquet,
*Automorphic forms and automorphic representations* (1979), §§4.1–4.2, printed
pp. 194–195 (PDF pp. 189–190). They are continuous functions on `G(𝔸_F)` that are `C^∞` in
the archimedean variable and locally constant in the finite variable. They are left
`G(F)`-invariant, right invariant under one compact open subgroup of `G(𝔸_f)`,
`K_∞`-finite, `Z(𝔤)`-finite and slowly increasing. These conditions impose no invariance
under `A_G`. Below, `A_cusp^{A_G}` is the space of cusp forms in this sense that are also
invariant under `A_G`. Getz and Hahn's literal carrier, the algebraic tensor product of
(6.1), printed p. 158 (PDF p. 172), has no nonzero cusp forms once `G` has a proper
parabolic `F`-subgroup (Library note `notes/automorphic/getz-hahn-literal-tensor-boundary.md`;
see also `Langlands/Global/AdelicL2CuspidalMultiplicityComparisonStatement.md`).

### The two directions of the bijection

The map is well defined because the finite vectors of an irreducible closed invariant
subspace of the cuspidal part form an irreducible module
(`Langlands.Global.AdelicL2CuspidalAlgebraicIrreducibilityStatement`, Getz–Hahn
Theorem 6.6.2) consisting of cusp forms (the proof of (9.40), printed p. 266, PDF
p. 278). It is injective because unitary equivalence of the closed subspaces is
reflected by equivalence of their finite vectors
(`Langlands.Global.AdelicL2CuspidalEquivalenceReflectionStatement`, Getz–Hahn
Theorem 6.6.4, printed p. 172, PDF p. 186). The present statement is the surjectivity.

Getz and Hahn prove it in two places. The projection argument is in the paragraph leading
to (9.42), printed pp. 265–266 (PDF pp. 277–278): a cuspidal automorphic representation `π`
realized as a subspace `W ≤ A_cusp^{A_G}` has a nonzero orthogonal projection to
`L²_cusp(σ)` for some discrete cuspidal `σ` (Corollary 9.1.3), and then `π ≅ σ_fin` by
Theorem 6.6.4. The final sentence of the proof, printed p. 267 (PDF p. 279), deduces the
bijection from what precedes it.

### Submodules and subquotients

Definition 6.5.2 allows subquotients, while the statement, like the proof in the book,
works with submodules. By (9.41) `A_cusp^{A_G}` is the sum of its isotypic components, and
each of them is a sum of irreducible submodules (printed p. 169). So `A_cusp^{A_G}` is a sum
of irreducible submodules, hence semisimple, and every irreducible subquotient of
`A_cusp^{A_G}` is isomorphic to an irreducible submodule.

### The carrier

The statement takes `M` among the smooth finite vectors of `S`, a space that contains
`A_cusp^{A_G}`. Let `φ` be an `A_G`-invariant cusp form in the convention above. Since `A_G` is
central, invariance under right translation by `A_G` is invariance under left
translation, so `φ` is left invariant under `A_G G(F)` and is a function on `[G]`. It is
rapidly decreasing, hence bounded (Theorem 9.7.1, printed p. 264, PDF p. 276), and `[G]`
has finite measure, so `φ` defines a vector of `L²([G])`. Its constant terms along the
proper parabolic subgroups vanish, so this vector lies in `L²_cusp([G])`. It is a smooth
vector of the right regular representation of `G(F_∞)`: the derivatives `Xφ`, for `X` in
the universal enveloping algebra, are again `A_G`-invariant cusp forms, hence bounded, and
right translation preserves the supremum norm, so the difference quotients of the orbit
map converge in `L²([G])`. On such vectors `lieDerivative I π X` is the class of the
pointwise derivative. A submodule `W ≤ A_cusp^{A_G}` that is irreducible as a
`(𝔤, K_∞) × G(𝔸_f)`-module is therefore a subspace `M` as in the hypotheses.

The carrier contains `A_cusp^{A_G}`, and it is defined without separate `Z(𝔤)`-finiteness
or growth conditions. The conclusion shows that an irreducible `M` in it is the space of
finite vectors of an irreducible closed invariant subspace, so it is admissible.

### The form of the conclusion

The conclusion `V ⊓ Fn = M` is an equality of subspaces, stronger than the isomorphism
`π ≅ σ_fin` of the book. It follows from the results of the book as follows. Decompose
`S` into irreducible closed invariant subspaces (Corollary 9.1.3) and choose a summand
`P` onto which the orthogonal projection of `M` is nonzero. The projection commutes with
the group action and with the Lie derivatives, so its restriction to `M` is a module map
`M → P_fin`; it is injective because `M` is irreducible and surjective because `P_fin` is
irreducible (Theorem 6.6.2). Its inverse is a module map from `P_fin` into the smooth
finite vectors of `S`, and by the restriction isomorphism of
`Langlands/Global/AdelicL2CuspidalMultiplicityComparisonStatement.md` (Theorem 9.7.3,
multiplicity clause) it is the restriction of a bounded intertwiner `T : P → S`. By
Schur's lemma `T` is a nonzero multiple of an isometry, so `T(P)` is closed, irreducible
and equal to the closure of `T(P_fin) = M`; and since `T` and its inverse on `T(P)`
preserve finite vectors, `T(P) ⊓ Fn = T(P_fin) = M`.

Registered sources: `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`;
`borel-jacquet-1979-automorphic`, SHA-256
`3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`.
