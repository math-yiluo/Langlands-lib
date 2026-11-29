# Faces of the closed chamber cut out by simple roots

Module `Langlands.LinearAlgebra.GMFamilySimpleRootFaces`, namespace `Langlands.GMFamily`.

Let `R` be a root set (`IsRootSet`, module `Langlands.LinearAlgebra.GMFamilies`) in a real inner
product space `E`, let `h₀ ∈ E` be a point at which no root vanishes, and let
`B = positiveSimpleRoots R h₀` be the indecomposable roots positive at `h₀`, the simple roots of
the chamber of `h₀`. This module studies the faces of the closed chamber `chamberClosure R h₀`
cut out by subsets of `B`. It supplies the face geometry used by
`Langlands.LinearAlgebra.GMFamilyWeylChambers` and, through it, by the proof of
`Langlands.Global.StandardChamberParametrizationStatement`.

## Source

The facts are standard: N. Bourbaki, *Lie groups and Lie algebras, Chapters 4–6* (Springer,
2002; registered as `bourbaki-lie-iv-vi-2002-scribd-original-text`), Ch. V, §1, nos. 2–4
(facets, chambers, walls) and Ch. VI, §1, nos. 5–6 (chambers and bases, positive roots). The Lean
proofs below are direct and use only the
Library's facts on simple roots: `root_mem_closure_positiveSimpleRoots` (a positive root is a sum
of simple roots), `linearIndependent_positiveSimpleRoots`, `positiveSimpleRoots_inner_nonpos`
(distinct simple roots are obtuse), `coeff_nonneg_of_obtuse`, `exists_inner_values` and
`exists_pos_perturbation`.

## The definition

`IsSimpleFacePoint R h₀ S x` (for a set `S ⊆ E`, intended to be a set of simple roots) says
that every `b ∈ S` vanishes at `x`, `⟪b, x⟫ = 0`, and every simple root `b ∈ B ∖ S` is positive
at `x`, `0 < ⟪b, x⟫`. For `S ⊆ B` this is the open face (facet) of type `S` of the closed chamber
of `h₀` in Bourbaki's sense (Ch. V, §1, no. 2). It is an internal definition of the Library, used to
describe the chambers of a Levi space as images of such faces.

## Results and proofs

- `inner_eq_zero_of_mem_span`, `mem_orthogonal_span_iff`: a vector orthogonal to every element of
  `S` is orthogonal to `span S`, so `x ∈ (span ℝ S)ᗮ ↔ ∀ b ∈ S, ⟪b, x⟫ = 0`. Proof: induction on
  the span.
- `inner_nonneg_of_isSimpleFacePoint`: on a face point `x` of type `S`, every positive root `β`
  satisfies `0 ≤ ⟪β, x⟫`, and `⟪β, x⟫ = 0` forces `β ∈ span S`. Proof: induction on the additive
  closure of `B`, which contains `β` by `root_mem_closure_positiveSimpleRoots`; for a simple root
  both properties come from the definition, and for a sum of two terms with nonnegative values a
  zero sum forces both values to vanish.
- `isSimpleFacePoint_mem_chamberClosure`: face points lie in the closed chamber.
- `mem_posSet_or_neg_mem_posSet`: every root or its negative is positive at `h₀`.
- `inner_eq_zero_iff_of_isSimpleFacePoint`: a root vanishes at a face point exactly when it lies
  in `span S`; `inner_pos_iff_of_isSimpleFacePoint`: it is positive there exactly when it is
  positive at `h₀` and not in `span S`. Both follow from the previous facts applied to `β` or `-β`.
- `mem_of_mem_span_positiveSimpleRoots`: for `S ⊆ B`, a simple root in `span S` lies in `S`,
  by linear independence of `B`.
- `exists_isSimpleFacePoint` (finite dimension): every face of type `S ⊆ B` is nonempty. Since
  `B` is linearly independent, `exists_inner_values` gives `x` with `⟪b, x⟫ = 0` for `b ∈ S` and
  `⟪b, x⟫ = 1` for `b ∈ B ∖ S`.
- `isSimpleFacePoint_add_smul`: a face is open in `(span S)ᗮ`: for `z` orthogonal to `S` some
  `x + t z`, `t > 0`, is still a face point (`exists_pos_perturbation` keeps the finitely many
  positive values positive). `eq_of_eq_on_isSimpleFacePoint`: two linear maps that agree on the
  face agree on every `z ∈ (span S)ᗮ`, comparing them at `x` and at `x + t z`.
- `apply_mem_of_mem_span_iff` (**transport of simple roots**): let `u` be a linear isometry with
  `u⁻¹ R ⊆ R`, and `S₁`, `S₂ ⊆ B` with `β ∈ span S₁ ↔ u β ∈ span S₂` for roots `β`, and `u β`
  positive for positive roots `β ∈ span S₁`. Then `u b ∈ S₂` for every simple root `b ∈ span S₁`.
  Proof: `u b` is a positive root in `span S₂`. Take a face point `z` of type `S₂`. If
  `u b = p + q` with `p, q` positive, then `⟪u b, z⟫ = 0` and nonnegativity force `p, q ∈ span S₂`;
  their preimages `u⁻¹ p`, `u⁻¹ q` are roots in `span S₁`, positive (otherwise `u` would send the
  positive root `-u⁻¹ p` to the negative root `-p`), and sum to `b`, contradicting the simplicity
  of `b`. So `u b` is simple and lies in `span S₂`, hence in `S₂`.
- `inner_nonpos_of_mem_span` (**nonnegativity of the inverse Cartan matrix**; the key step is
  Bourbaki Ch. V, §3, no. 5, Lemma 6 (i)): for `S ⊆ B` and `e ∈ span S` with
  `⟪b, e⟫ ≥ 0` for all `b ∈ S`, every simple root `b' ∉ S` has `⟪b', e⟫ ≤ 0`. Proof: write
  `e = ∑ c_b b` over `S`; since the roots of `S` are linearly independent and pairwise obtuse,
  `coeff_nonneg_of_obtuse` gives `c_b ≥ 0`, and `⟪b', b⟫ ≤ 0` for `b ≠ b'`.
