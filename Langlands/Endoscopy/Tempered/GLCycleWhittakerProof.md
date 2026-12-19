# Proof of the stability of Whittaker data on twisted cyclic products

The theorem `Langlands.Endoscopy.Tempered.glCycleWhittaker` proves
`GLCycleWhittakerStatement` (module `Langlands.Endoscopy.Tempered.GLCycleWhittakerStatement`).
The proof uses only group theory and the Library's lemmas on the pinned twist; it
uses no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## Product data

- `mem_cycleSubgroup`: `g ∈ cycleSubgroup N m ↔ ∀ i, g i ∈ N`.
- `mulSingle_mem_cycleSubgroup`: an element `Pi.mulSingle j x`, equal to `x` at `j` and
  to `1` elsewhere, lies in `N^{m+1}` exactly when `x ∈ N`.
- `cycleCharacter_apply` expands the product character as `∏ i, χ (u i)`, and
  `cycleCharacter_mulSingle` evaluates it on `Pi.mulSingle j x` to `χ x`.
- `preservesCharacter_id`: the identity preserves every pair `(N, χ)`.

## The key lemma

`preservesCharacter_pi`: let `η` be an endomorphism of `Fin (m + 1) → H` with
`η g i = φ i (g (π i))` for a permutation `π` and endomorphisms `φ i` of `H`. Then
`η` preserves `(cycleSubgroup N m, cycleCharacter N m χ)` if and only if every `φ i`
preserves `(N, χ)`.

- Only if: `η (Pi.mulSingle (π i) x) = Pi.mulSingle i (φ i x)`. Membership of these
  single-entry elements in `N^{m+1}` gives `φ i x ∈ N ↔ x ∈ N`. Evaluating the product
  character on them gives `χ (φ i x) = χ x`.
- If: membership of `η g` is membership of every `φ i (g (π i))`, that is of every
  `g (π i)`. For `u ∈ N^{m+1}` with `η u ∈ N^{m+1}` the product `∏ χ (φ i (u (π i)))`
  equals `∏ χ (u (π i))`, which equals `∏ χ (u i)` after reindexing by `π`
  (`Equiv.prod_comp`).

## The three twists

- `cycleShift θ m` has `π = finRotate (m + 1)` and `φ i = θ` for `i = Fin.last m`, the
  identity otherwise (`cycleShift_apply`). `kmswShift θ m` has
  `π = (finRotate (m + 1)).symm` and `φ i = θ` for `i = 0`. `cycleReverse m` has
  `π = Fin.revPerm` and every `φ i` the identity.
- `forall_preservesCharacter_ite`: when `φ` is `θ` at one index and the identity
  elsewhere, every `φ i` preserves `(N, χ)` exactly when `θ` does. This gives
  `preservesCharacter_cycleShift_iff` and `preservesCharacter_kmswShift_iff`.
  `preservesCharacter_cycleReverse` follows from `preservesCharacter_id`.

## General linear groups

- `entrywiseAut_mem_upper_iff`: `σ` applied to each entry keeps a matrix upper
  unipotent, and so does the converse, since `σ` is injective and fixes `0` and `1`.
- `preservesCharacter_entrywiseAut`: the superdiagonal sum of the conjugate matrix is
  `σ` of the superdiagonal sum (`map_sum`), and `ψ ∘ σ = ψ`. The case `n = 0`, where
  the character is trivial, holds by definition.
- `preservesCharacter_glTwist`: `Endoscopy.glTwist_mem_upper` and the involutivity
  `Endoscopy.glTwist_glTwist` give `N.comap θ = N`. The character identity is
  `Endoscopy.entrywiseCharacter_upperTwist`.
- `preservesCharacter_gl` checks the three choices of `θ` and applies the generic
  results, which gives clause 2 of the statement.
- Clause 3: `Whittaker.entrywiseCharacter_eq_standardCharacter` rewrites
  `standardCharacter ψ.tracePullback n` as `entrywiseCharacter ψ.tracePullback.complex
  (n + 1)`. The character `x ↦ ψ (Tr_{E/F} x)` is `σ`-invariant by
  `Algebra.trace_eq_of_algEquiv`, so clause 2 applies.
