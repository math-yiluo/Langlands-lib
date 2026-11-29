# Reduced chains of rank-one steps in a finite Coxeter group

Module `Langlands.Group.RelativeWeylReducedRankOneChain`, namespace
`Langlands.Group.RelativeWeylIndexing`. It is a helper module for the proof
`Langlands.Global.intertwiningInvertedElementaryChain` (module
`Langlands.Global.AdelicIntertwiningInvertedElementaryChain`) and has no statement of its own.
It imports `Langlands.Group.RelativeWeylRankOneChain` and uses its notions `IsRankOneStep` and
its Coxeter lemmas.

## Setting and notation

`B : Type u`, `W : Type v`, `[Group W]`, `M : CoxeterMatrix B`, `cs : CoxeterSystem M W` and
`[DecidableEq B]`. Write `s_i = cs.simple i`, `ℓ = cs.length` and `W_I = standardSubgroup cs I`.
The main theorem also assumes `[Fintype B]` and `[Finite W]`.

## Why this module exists

The chains `HasRankOneChain` of `Langlands.Group.RelativeWeylRankOneChain` record only the
steps and their partial products. The predicate `IsRankOneStep` does not tie the index `a` to
the step `g`: `IsRankOneStep cs I I a 1` holds for every `a ∉ I`. So a chain alone does not say
which roots its steps invert. The chain built by the recursion of Bernstein–Zelevinsky 6.5 has more structure:
the lengths add along it and each removed index is a right descent of what remains. This module
repeats the recursion and records these two facts, which locate each step root among the roots
inverted by the whole element.

## Declarations

* `HasReducedRankOneChain cs I J x` (a `Prop`): there are `m`, index sets
  `Ls : Fin (m + 1) → Finset B`, indices `as : Fin m → B`, steps `gs : Fin m → W` and partial
  products `xs : Fin (m + 1) → W` with `Ls 0 = I`, `Ls (Fin.last m) = J`, `xs 0 = 1`,
  `xs (Fin.last m) = x`, and for every `t : Fin m`:
  1. `IsRankOneStep cs (Ls t) (Ls (t+1)) (as t) (gs t)`;
  2. `xs (t+1) = gs t * xs t`;
  3. `ℓ x = ℓ (x (xs t)⁻¹) + ℓ (xs t)`;
  4. `ℓ (x (xs t)⁻¹ s_{as t}) < ℓ (x (xs t)⁻¹)`.

  Clauses 1 and 2 are those of `HasRankOneChain`. Here `x (xs t)⁻¹ = g_{m-1} ⋯ g_t`.
* `hasReducedRankOneChain_refl`: the empty chain from `I` to `I` for `x = 1`.
* `hasReducedRankOneChain_cons`: from a rank-one step `g` from `I` to `J` along `a`, a reduced
  chain from `J` to `K` for `x`, length additivity `ℓ (x g) = ℓ x + ℓ g` and the descent
  `ℓ (x g s_a) < ℓ (x g)`, a reduced chain from `I` to `K` for `x g`. The new partial products
  are `Fin.cons 1 (fun t => xs t * g)`. For the old steps, `x g (xs t g)⁻¹ = x (xs t)⁻¹`, and
  clause 3 for `x g` follows from clause 3 for `x`, the additivity hypothesis and two
  subadditivity inequalities.
* `hasReducedRankOneChain_of_right_minimal` (`[Fintype B] [Finite W]`): for every `n`, every
  `x` with `ℓ x = n` that is right `IL`-minimal (`ℓ x ≤ ℓ (x y)` for `y ∈ W_IL`) and satisfies
  `g ∈ W_IM ↔ x⁻¹ g x ∈ W_IL` for all `g` has `HasReducedRankOneChain cs IL IM x`.
* `length_lt_simple_mul_of_length_mul`: if `ℓ (U v) = ℓ U + ℓ v` and `ℓ (U s_a) < ℓ U`, then
  `ℓ v < ℓ (s_a v)`. Otherwise `ℓ (s_a v) < ℓ v` and
  `ℓ (U v) ≤ ℓ (U s_a) + ℓ (s_a v) < ℓ U + ℓ v`.
* `length_lt_simple_mul_mul_of_reducedSteps`: given the four clauses above for every step `t`
  (the body of `HasReducedRankOneChain`), and `u` with `ℓ (x u) = ℓ x + ℓ u`, then
  `ℓ (xs t * u) < ℓ (s_{as t} * (xs t * u))` for every `t`. The lengths add in
  `x u = (x (xs t)⁻¹)(xs t u)` (clause 3, the hypothesis on `u` and subadditivity), so the
  previous lemma applies with clause 4.

In the language of roots, for a Coxeter group realized as a Weyl group with
`ℓ w < ℓ (w s_a) ↔ w a > 0`: the last lemma says that the root `(xs t u)⁻¹ a_t` is positive,
and clause 4 says that `x (xs t)⁻¹ a_t = (x u)((xs t u)⁻¹ a_t)` is negative. So the simple root
`a_t` of step `t`, pulled back by the inverse `(xs t u)⁻¹` of the partial product, is a positive
root made negative by `x u`. The simple root `a_t` itself need not be inverted by `x u`. For
example, in type `A₂` with `u = 1`, the chain `s₁` then `s₂` gives `x = s₂ s₁` with lengths
adding, partial products `xs 0 = 1`, `xs 1 = s₁`, and step roots `α₁`, `α₂`. Here `x α₂ = α₁`
is positive, while the pulled-back root `s₁⁻¹ α₂ = α₁ + α₂` satisfies
`x (α₁ + α₂) = -α₂ < 0`. When `x` is right `IL`-minimal, every `u ∈ W_IL` satisfies the
hypothesis (`length_mul_of_right_minimal`).

## Proof of `hasReducedRankOneChain_of_right_minimal`

Strong induction on `n = ℓ x`, with the same steps as the proof of
`hasRankOneChain_of_right_minimal`.

* If `x = 1`, then `W_IL = W_IM`, so `IL = IM` (`standardSubgroup_injective`), and the chain is
  empty.
* Otherwise take a right descent `α` of `x` (`exists_rightDescent_of_ne_one`); minimality gives
  `α ∉ IL`. Put `S = insert α IL`, let `w₀`, `wI` be longest elements of `W_S` and `W_IL`, and
  `ŵ = w₀ wI`. As there, `ŵ` is a rank-one step from `IL` to some `K ⊆ S` along `α`, and
  `x wI = x' w₀` with `x'` right `S`-minimal, `x' = x ŵ⁻¹` and `ℓ x' < ℓ x`. The induction
  hypothesis gives a reduced chain from `K` to `IM` for `x'`.
* Prepending `ŵ` with `hasReducedRankOneChain_cons` needs two more facts.
  `ℓ (x' ŵ) = ℓ x' + ℓ ŵ` holds because `x'` is right `S`-minimal and `ŵ ∈ W_S`
  (`length_mul_of_right_minimal`). The descent `ℓ (x' ŵ s_α) < ℓ (x' ŵ)` is the choice of `α`,
  since `x' ŵ = x`.

## Provenance

The recursion is Bernstein–Zelevinsky's proof 6.5 of their Lemma 2.17 (registered source
`bernstein-zelevinsky-1977-induced-i`, I. N. Bernstein and A. V. Zelevinsky, *Induced
representations of reductive p-adic groups I*, Ann. Sci. ENS 10 (1977), 6.5(2)–(4), journal
pp. 469–470). In 6.5(4) the element `w` is reduced by a simple root `α ∉ Γ` with `w(α) < 0`,
which is the right descent used here. Clauses 3 and 4 are not stated there; they are what the
recursion gives when the decomposition `x = x' ŵ` is length-additive at every stage.

The root-theoretic reading of these clauses is the standard behaviour of inversion sets under
length-additive products. If `ℓ (y z) = ℓ y + ℓ z` and `γ > 0` with `y γ < 0`, then `z⁻¹ γ` is
positive and is inverted by `y z`. The root inverted by the product is the pullback `z⁻¹ γ` by
the inverse of the right factor, not `γ` itself. For the split components of standard Levis,
Mœglin–Waldspurger I.1.8 (c) (registered source `moeglin-waldspurger-1995-spectral-decomposition`,
chapter file `05.1_pp_1_18_Hypotheses_and_general_notation.pdf`, pp. 14–15) states the
corresponding equality: for a decomposition `w = s_{α_l} ⋯ s_{α_1}` into `l = ℓ(w)` elementary
symmetries, the positive indivisible roots of `T_M` inverted by `w` are exactly the step roots
`α_j` pulled back by the inverse prefixes `(s_{α_{j-1}} ⋯ s_{α_1})⁻¹`. This module uses only
one direction, per step and in the Coxeter group of the maximal split torus. The lemma
`length_lt_simple_mul_mul_of_reducedSteps` shows that the simple root `a_t` of step `t`, pulled
back by `(xs t u)⁻¹`, is positive. Clause 4 shows that `x u` makes it negative. The module does
not assert that every root inverted by `x u` arises in this way. Bernstein–Lapid §8.6 use the
decomposition in the same way: the singular hyperplanes of `M(w, λ)` are of the form
`⟨λ, β^∨⟩ = c` with `β > 0` and `wβ < 0`.
