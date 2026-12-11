# Cartan subalgebras through an element, and dominant real-regular elements

The module `Langlands.Algebra.HarishChandra.CartanThroughElement` proves two auxiliary facts
used to choose a Cartan subalgebra and a positive system adapted to a parabolic subalgebra:
a Cartan subalgebra through a given semisimple element (for instance the element of `𝔞`
defining a parabolic subalgebra), and an ordering of the roots compatible with that element:
every root positive for the ordering has nonnegative real part on it. They stand in for the
choice, in the proof of Wallach, *Real Reductive Groups I* (1988), Lemma 4.1.3 (printed
p. 109), of a Cartan subalgebra of `𝔤_ℂ` containing `𝔞` and a system of positive roots
compatible with the roots of `(P, A)`. Both results are standard; the proofs below are the
ones implemented.

## Statements

- `lieCentralizerOf K x` is the centralizer `{y | [x, y] = 0}` of an element `x` of a Lie
  algebra `L` over a field `K`, as a Lie subalgebra (it is closed under brackets by the Jacobi
  identity); `mem_lieCentralizerOf` unfolds membership.
- `exists_isCartanSubalgebra_mem`: let `L` be a finite-dimensional Lie algebra over an
  infinite field `K` and `x ∈ L` such that `[x, [x, y]] = 0` implies `[x, y] = 0` for every
  `y` (that is, `ker (ad x)² = ker (ad x)`; this holds when `ad x` is semisimple). Then some
  Cartan subalgebra of `L` (nilpotent and self-normalizing, `LieSubalgebra.IsCartanSubalgebra`)
  contains `x`.
- `exists_isRealRegular_dominant`: let `L` be a finite-dimensional complex Lie algebra, `𝔥` a
  split Cartan subalgebra (`IsSplitCartan H`, module `ParabolicIndependenceStatement`) and
  `H₀ ∈ 𝔥`. Then there is `Y ∈ 𝔥` that is real-regular (`IsRealRegular H Y`: every nonzero
  root has nonzero real part at `Y`) such that every weight `χ` of `𝔥` on `L` with
  `weightSpace L χ ≠ ⊥` and `Re χ(Y) > 0` satisfies `Re χ(H₀) ≥ 0`.

## Proofs

- `exists_isCartanSubalgebra_mem`. Let `𝔠` be the centralizer of `x`. Mathlib's
  `LieAlgebra.exists_isCartanSubalgebra_engel` (over an infinite field) gives a Cartan
  subalgebra `𝔟` of `𝔠`. Since `x` is central in `𝔠`, it normalizes `𝔟`, so `x ∈ 𝔟` by
  self-normalization. Let `𝔱` be the image of `𝔟` in `L`; it is nilpotent, being isomorphic to
  `𝔟`. If `y` normalizes `𝔱`, then `[x, y] ∈ 𝔱 ⊆ 𝔠`, so `[x, [x, y]] = 0`, and the hypothesis
  gives `y ∈ 𝔠`. Then `y` normalizes `𝔟` inside `𝔠`, so `y ∈ 𝔟` and `y ∈ 𝔱`. Hence `𝔱` is
  self-normalizing.
- `exists_isRealRegular_dominant`. Fix a weight basis `B` of `𝔥` (`IsSplitCartan.nonempty_weightBasis`,
  module `BorelIndependence`); its finitely many weights `B.w a` include every weight with a
  nonzero weight space (`WeightBasis.exists_index`). For each nonzero weight `w` the real
  hyperplane `ker (Re ∘ w)` of `𝔥` (viewed as a real vector space) is proper: if `w(h) ≠ 0`,
  then `Re w(conj(w(h)) h) = |w(h)|² ≠ 0`. A real vector space is not a finite union of proper
  subspaces (`Submodule.exists_forall_notMem_of_forall_ne_top`), so some `Y₁` has
  `Re w(Y₁) ≠ 0` for every nonzero weight `w`. Put `s_a = Re w_a(Y₁)`, `r_a = Re w_a(H₀)`,
  `t = 1 + Σ_a |s_a| / |r_a|` and `Y = Y₁ + t H₀`, so `Re w_a(Y) = s_a + t r_a` with
  `|s_a| < t |r_a|` whenever `r_a ≠ 0`.
  - `Y` is real-regular (`WeightBasis.isRealRegular_iff`): if `r_a = 0` then
    `Re w_a(Y) = s_a ≠ 0`; otherwise `s_a + t r_a` has the sign of `r_a`.
  - If `Re w_a(Y) > 0` and `r_a < 0`, then `s_a + t r_a < |s_a| - t |r_a| < 0`, a
    contradiction; hence `r_a ≥ 0`.
