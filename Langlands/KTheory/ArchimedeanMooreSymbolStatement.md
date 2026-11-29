# Moore's theorem for continuous bilinear archimedean Steinberg symbols

The module `Langlands.KTheory.ArchimedeanMooreSymbolStatement` states Moore's
classification of continuous Steinberg cocycles on the real and complex unit
groups, read for bilinear cocycles. It defines the proposition
`Langlands.KTheory.ArchimedeanMooreSymbolStatement`. The file states the theorem
and does not prove it.

## The statement

The proposition has one universe parameter `u`. It quantifies over every
`A : Type u` with `CommGroup A`, a topology, `IsTopologicalGroup A`,
`T2Space A`, `LocallyCompactSpace A` and `TopologicalSpace.SeparableSpace A`.
For each such `A` it asserts the conjunction of two clauses.

1. **Real units.** Let `s : SteinbergSymbol ℝ A` be such that
   `fun p : ℝˣ × ℝˣ ↦ s p.1 p.2` is continuous. Then there is exactly one
   homomorphism `f : rootsOfUnity 2 ℝ →* A` with
   `s a b = f (realQuadraticHilbertSymbol a b)` for all `a b : ℝˣ`.
2. **Complex units.** Let `s : SteinbergSymbol ℂ A` be such that
   `fun p : ℂˣ × ℂˣ ↦ s p.1 p.2` is continuous. Then `s a b = 1` for all
   `a b : ℂˣ`.

`SteinbergSymbol F A` (module `Langlands.KTheory.MilnorK2`) is a function
`Fˣ → Fˣ → A` that is multiplicative in each argument and sends every pair of
units with `a + b = 1` in `F` to `1`. `realQuadraticHilbertSymbol` (module
`Langlands.KTheory.ArchimedeanHilbertSymbol`) takes the value
`realQuadraticNegOne`, the element `-1` of `rootsOfUnity 2 ℝ`, on pairs of
negative units and the value `1` on all other pairs.

## Topologies

The unit groups `ℝˣ` and `ℂˣ` carry Mathlib's instance
`Units.instTopologicalSpaceUnits`, the topology induced by `a ↦ (a, a⁻¹)` into
`F × Fᵐᵒᵖ`. Inversion is continuous away from `0` in `ℝ` and in `ℂ`, so by
Mathlib's `Units.isEmbedding_val₀` this is the subspace topology of the nonzero
elements. The domain `ℝˣ × ℝˣ` (or `ℂˣ × ℂˣ`) has the product topology, so the
continuity hypothesis is joint continuity in both arguments, as in Moore's
condition (5).

## Coefficient groups

Moore takes `A` to be a locally compact separable abelian group (Definition 3.1
and Lemma 3.3). The statement requires `A` to be Hausdorff (`T2Space A`), the
usual convention for locally compact groups. Moore's proof of Lemma 3.3 uses
that the characters of `A` separate its points, which holds for Hausdorff
locally compact abelian groups. `TopologicalSpace.SeparableSpace A` asks for a
countable dense subset. Every second-countable space is separable, so the statement
applies to every locally compact, second-countable, Hausdorff abelian group.

## Relation to Moore's theorem

Moore's Definition 3.1 lets `S(A)` be the set of functions `b : k* × k* → A`
satisfying

1. `b(s, tr) b(t, r) = b(st, r) b(s, t)` and `b(1, s) = b(s, 1) = 1`;
2. `b(s, t) = b(t⁻¹, s)`;
3. `b(s, t) = b(s, −st)`;
4. `b(s, t) = b(s, (1 − s)t)` for `s ≠ 1`;
5. `b` is continuous.

Moore notes on p. 171 that for a bilinear `b`, conditions (1)–(4) can be
replaced by the single identity `b(s, (1 − s)t) b(t, s) = 1`. Taking `t = 1`
gives the Steinberg relation `b(s, 1 − s) = 1`. Conversely, a bimultiplicative
map with the Steinberg relation is skew-symmetric, `b(s, t) b(t, s) = 1`
(Milnor, pp. 94–95), so it satisfies Moore's identity. The bilinear elements of
`S(A)` are therefore exactly the Steinberg symbols on `k*` that are jointly
continuous. These are the objects the two clauses quantify over.

Moore's subgroup `S₀(A)` (p. 170) is defined as follows.

- For `k = ℝ`, `b₀ : ℝ* × ℝ* → ℤ` takes the value `1` when both arguments are
  negative and `0` otherwise. `S₀(A)` consists of the composites `f ∘ b₀` with
  `f ∈ Hom(ℤ, A)`. Moore observes that the reduction of `b₀` modulo `2` is the
  real norm residue symbol.
- For `k = ℂ`, `S₀(A) = (0)`.

Theorem 3.2 (pp. 171–172) states that `S₀(A) = S(A)` when `k` is real or complex.

In the real case, bilinearity limits the possible `f`. Write
`b = f ∘ b₀`. Then `b(−1, −1) = f(1)` and

`b(−1, −1)² = b(1, −1) = 1`,

so `f(1)` has order dividing `2`. The homomorphism `f` therefore factors through
`ℤ/2ℤ`. Identifying `ℤ/2ℤ` with `rootsOfUnity 2 ℝ = {1, −1}` by `1 ↦ −1`
turns the reduction of `b₀` into `realQuadraticHilbertSymbol` and `f` into a
homomorphism `rootsOfUnity 2 ℝ →* A` that sends `realQuadraticNegOne` to
`b(−1, −1)`. The factor is unique because `realQuadraticHilbertSymbol` takes
the value `realQuadraticNegOne`, which generates `rootsOfUnity 2 ℝ`, at the pair
`(−1, −1)`. This explains the codomain `rootsOfUnity 2 ℝ` in place of Moore's
`ℤ`. Moore's `S(A)` also contains cocycles that are not bilinear, such as `b₀`
itself with `A = ℤ`, and the statement does not cover these. In the complex case,
`S₀(A) = (0)` gives the constant value `1`.

The statement contains only the inclusion `S(A) ⊆ S₀(A)` for bilinear
cocycles, with uniqueness of the real factor. It does not assert the converse,
that every composite `f ∘ realQuadraticHilbertSymbol` is a continuous Steinberg
symbol.

## Sources

- C. C. Moore, *Group extensions of p-adic and adelic linear groups*,
  Publications Mathématiques de l'IHÉS 35 (1968), 5–70. Definition 3.1 is on
  p. 169, the sign cocycle `b₀` and `S₀(A)` on p. 170, the remark on bilinear
  cocycles and the statement of Theorem 3.2 on p. 171, and the end of its proof
  on p. 172. These page numbers are the ones printed at the foot of the pages.
  The same pages carry the journal page heads 17–20 and are PDF pp. 13–16.
  Literature ID `moore-1968-group-extensions`, SHA-256
  `dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`.
- John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
  Studies 72 (1971). Corollary 11.3 and the definition of a Steinberg symbol
  are on printed p. 94, and the skew-symmetry `c(x, y) = c(y, x)⁻¹` and the
  identity `c(x, −x) = 1` are on printed pp. 94–95 (PDF pp. 98–99). Literature
  ID `milnor-1971-introduction-algebraic-k-theory`, SHA-256
  `cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
