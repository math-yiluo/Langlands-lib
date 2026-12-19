# Whittaker data on twisted cyclic products of general linear groups

`GLCycleWhittakerStatement` states that the Whittaker data used to normalize
transfer factors are stable under the twists of a cyclic product `G^{m+1}`, for a
general group and for `G = GL(n, E)`. The twisted cyclic product and its two shifts
are those of `Langlands.Endoscopy.Tempered.CycleDescentStatement`. The module states
the theorem and does not prove it.

## Sources

- Kaletha–Mínguez–Shin–White, *Endoscopic classification of representations: inner
  forms of unitary groups*, arXiv:1409.3731 (2014), file `chap1param.tex`. In the
  subsection "Simple descent for twisted endoscopy" (label `sec:prelsimp`), the product
  `G̃* = G* × ⋯ × G*` takes the product pinning, and the source states that the shift
  `θ̃*(g₁, …, gₙ) = (θ*(gₙ), g₁, …, g_{n-1})` preserves this pinning when `θ*`
  preserves the pinning of `G*`. Earlier in the same file, the paragraph on the
  normalization of twisted transfer factors says that a pinning and a nontrivial
  additive character `ψ_F` determine the Whittaker datum used for the normalization
  (citing Kottwitz–Shelstad, §5.3).
- Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
  A-packets of classical groups*, arXiv:2410.13504v3. §1.1 (p. 16) puts
  `ψ_E = ψ_F ∘ tr_{E/F}`; §1.2 (p. 17) takes the Whittaker datum `w` given by an
  `F`-splitting and `ψ_F`, restricted to Levi subgroups; §1.4 (p. 18) defines the
  involution `θ(x) = J ᵗx̄⁻¹ J⁻¹` of `GL_N(E)`, with `J` the antidiagonal matrix with
  entries `1, -1, …, (-1)^{N-1}` from the top right corner down, and normalizes the
  intertwining operator `θ_W` by `Ω ∘ θ_W = Ω` for a `w`-Whittaker functional `Ω`,
  which presupposes that `θ` preserves `w`. In the Library this involution is `Langlands.Endoscopy.glTwist σ N hσ`, with
  `σ` the Galois conjugation; `Endoscopy.glTwist_entry` gives its entries
  `(-1)^i (-1)^j σ((g⁻¹)_{rev j, rev i})`, which are those of `J ᵗx̄⁻¹ J⁻¹`.

For `GL(n, E)` with its standard pinning (upper triangular Borel subgroup, diagonal
torus, elementary root vectors), the Whittaker datum given by an additive character `ψ`
of `E` is the subgroup `Uₙ(E)` of upper unipotent matrices with the character
`u ↦ ψ(u₁₂ + u₂₃ + ⋯ + u_{n-1,n})`. In the Library these are
`GeneralLinear.upperUnipotent n E` and `Whittaker.entrywiseCharacter ψ n`. For a
nontrivial unitary character `ψ` of `F`, `Whittaker.standardCharacter ψ.tracePullback n`
is the character for `ψ_E = ψ ∘ Tr_{E/F}` on `upperUnipotent (n + 1) E`.

## Definitions

- `PreservesCharacter η N χ`, for a group endomorphism `η` of `H`, a subgroup `N` and
  a character `χ : N →* ℂˣ`, means `N.comap η = N`, that is `η u ∈ N ↔ u ∈ N` for all
  `u`, and `χ (η u) = χ u` for all `u ∈ N`. For a Whittaker datum `(N, χ)` this says
  that `η` fixes the datum.
- `cycleSubgroup N m` is the product subgroup `N^{m+1}` of `Fin (m + 1) → H`.
- `cycleSubgroupEval N m i : cycleSubgroup N m →* N` is the `i`-th coordinate.
- `cycleCharacter N m χ` is the product character `(u₀, …, uₘ) ↦ χ u₀ ⋯ χ uₘ`. With
  `(N, χ)` the Whittaker datum given by a pinning of `H` and `ψ`, the pair
  `(cycleSubgroup N m, cycleCharacter N m χ)` is the Whittaker datum given by the
  product pinning of `H^{m+1}` and `ψ`.
- `cycleReverse m` is the automorphism `(g₀, …, gₘ) ↦ (gₘ, …, g₀)` of
  `Fin (m + 1) → H`. Conjugation by it turns `cycleShift θ m` into `kmswShift θ m`:
  `kmswShift θ m (g ∘ Fin.rev) = (cycleShift θ m g) ∘ Fin.rev`, the first identity in
  the algebraic clause of `CycleDescentStatement`. So it translates between the orders
  of the factors used in the two sources.

## Statement

`GLCycleWhittakerStatement` is the conjunction of three clauses.

1. **Any group.** For a group `H`, an endomorphism `θ`, a subgroup `N` with a character
   `χ` and `m : ℕ`:
   - `cycleShift θ m` preserves `(cycleSubgroup N m, cycleCharacter N m χ)` if and only
     if `θ` preserves `(N, χ)`;
   - the same holds for `kmswShift θ m`;
   - `cycleReverse m` preserves `(cycleSubgroup N m, cycleCharacter N m χ)`.

   The "if" direction of the first two items is the stability of the product pinning in
   Kaletha–Mínguez–Shin–White, written for Whittaker data. The "only if" direction
   shows that no weaker condition on `(N, χ)` suffices.
2. **`GL(n, E)`, any additive character.** Let `F` and `E` be fields with
   `[Algebra F E]`, `σ : E ≃ₐ[F] E` with `σ * σ = 1`, `n m : ℕ`, and
   `ψ : AddChar E ℂ` with `ψ (σ x) = ψ x` for all `x`. Let `θ` be one of three
   endomorphisms of `GeneralLinear n E`: the identity, the entrywise automorphism
   `BaseChange.entrywiseAut σ n`, or the pinned twist `Endoscopy.glTwist σ n hσ`. Then
   `θ` preserves `(upperUnipotent n E, entrywiseCharacter ψ n)`, and `cycleShift θ m`,
   `kmswShift θ m` and `cycleReverse m` preserve the product datum
   `(cycleSubgroup (upperUnipotent n E) m, cycleCharacter (upperUnipotent n E) m
   (entrywiseCharacter ψ n))`.
3. **`GL(n + 1, E)`, the character `ψ ∘ Tr_{E/F}`.** Let `F` be a topological field and
   `E` a finite separable extension with the module topology. Take `σ` and `θ` as in 2
   (with `n + 1` for `n`), and a nontrivial unitary character `ψ` of `F`. The same four
   assertions hold for the datum `(upperUnipotent (n + 1) E,
   standardCharacter ψ.tracePullback n)`. No invariance hypothesis on `ψ` is needed,
   because `Tr_{E/F} ∘ σ = Tr_{E/F}`.

Clauses 2 and 3 allow `σ` to be the identity, which covers the case `E = F`: then
`entrywiseAut σ n` is the identity and `glTwist σ n hσ` is the pinned inverse
transpose. For a quadratic extension `E/F` with Galois conjugation `σ`, the three
choices of `θ` are the identity, the conjugation, and the pinned inverse transpose
composed with the conjugation, as in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.4. The
statement needs neither a topology nor characteristic zero in clauses 1 and 2. It
therefore holds over every nonarchimedean local field of characteristic zero, the case
in the sources.

## Lean conventions

- `θ` ranges over the set
  `{MonoidHom.id _, (entrywiseAut σ n).toMonoidHom, (glTwist σ n hσ).toMonoidHom}`.
- The general clause takes `H : Type u`, and the `GL` clauses take `F : Type v` and
  `E : Type w`, so the definition has the universe parameters `u`, `v`, `w`.
- `PreservesCharacter` asks `N.comap η = N` and not `N.map η = N`, so that it makes
  sense for any endomorphism. For the automorphisms used here the two conditions are
  equivalent.
