# Harish-Chandra's compact discriminant bound from the Lie algebra bound

This module states and proves `Langlands.BaseChange.CompactCharacterBoundReductionStatement`:

> `LieAlgebraFourierBoundStatement.{u, u} → CompactCharacterDiscriminantBoundStatement.{u, uV}`.

The proof is `Langlands.BaseChange.compactCharacterBoundReduction`.

## Statement

- `CompactCharacterDiscriminantBoundStatement` (module
  `Langlands.BaseChange.CompactCharacterDiscriminantBoundStatement`) is the local boundedness
  clause of Harish-Chandra's Theorem 16.3 for `GL_n`. Let `F` be a nonarchimedean local field of
  characteristic zero, `ρ` an irreducible admissible representation of `GL_n(F)` and `K` a
  compact subset of `GL_n(F)`. Then there is a constant `C` with
  `‖c‖ |D(g)|_F^{1/2} ≤ C` for every regular semisimple `g ∈ K` and every character value `c`
  of `ρ` at `g`. Here `D` is the Weyl discriminant and `|·|_F` the normalized absolute value.
- `LieAlgebraFourierBoundStatement` (module
  `Langlands.HarmonicAnalysis.UnitConjugation.FourierBoundStatement`) is clauses (1) and (3) of
  Harish-Chandra's Theorem 4.4 for the Lie algebra `A` of the unit group of a
  finite-dimensional semisimple `F`-algebra. The Fourier transform of an invariant distribution
  with compactly generated support has a locally integrable density `Θ`, and
  `‖Θ‖ |η|_F^{1/2}` is bounded on compact sets, where `η = adjointEta F`.

The universe of the algebras in the hypothesis is the universe `u` of the field, since the
proof applies it to centralizer subalgebras of `M_n(F)`. The proof does not use regular
semisimplicity: the bound holds at every point of `K` where `ρ` has a character value.

## Origin

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups* (notes by
DeBacker and Sally, 1999), states Theorem 16.3 on printed p. 75 and deduces it in §21 (printed
pp. 84–86) by semisimple descent from the Lie-algebra Theorem 4.4 (printed p. 31), whose
clause (3) is recorded as Corollary 6.2 (printed p. 38). Near a semisimple `γ` the character is
compared with a Fourier transform on the centralizer Lie algebra, and every conjugacy class has
a semisimple element in its closure. This module carries out that reduction for `GL_n(F)`. The Library's descent of
characters is set up for the cyclic extensions `GL_n(E) ⋊ ℤ/l` of base change; the module uses
the extension of degree `l = 1` with `E = F` and `σ = 1`, which is `GL_n(F)` itself.

## Proof

Write `H = CyclicGLSemidirect 1 _ n` and `i = SemidirectProduct.inl : GL_n(F) → H`. Every
element of `H` is `i` of its matrix component (`inl_left_eq_of_cyclicComponent_one`), and `ρ`
extends to the representation `π = cyclicExtension … ρ` of `H` with `π ∘ i = ρ`, irreducible
and admissible.

### Near a semisimple point

`exists_nhds_characterBound` takes an adjoint semisimple `s ∈ H` with matrix component `s₀`.
It produces a neighbourhood `O` of `s` and a constant bounding `‖c‖ |D(g)|_F^{1/2}` whenever
`i g ∈ O` and `c` is a character value of `ρ` at `g`.

1. `cyclicGLSemisimpleDescent` gives the descent data at `s`: the centralizer algebra
   `S = adjointFixedAlgebra α` of `α = cyclicAdjointAlgEquiv s`, the conjugation map
   `q = adjointConjugationOnUnits α` on `GL_n(F) × U`, the slice distributions `T` on `U` and
   `T₀` on `S`, and the test pushforward `P` with `D ∘ P = μ ⊗ T`. Here `α X = s₀ X s₀⁻¹`.
2. `weylDiscriminantExpComparison` (module
   `Langlands.BaseChange.CompactCharacterBound.DiscriminantComparison`) gives a neighbourhood
   `V₀` of `0` in `S` and `C₃` with `|D(g)|_F ≤ C₃ |η_S(Z)|_F` whenever `g = exp(Z) s₀`,
   `Z ∈ V₀`. `cyclicDescendedLocalBound` (module
   `Langlands.BaseChange.CompactCharacterBound.DescendedFourierBound`) applies the hypothesis
   and gives an open `Y ∋ 0` and `Cb` such that each `y ∈ Y` is `exp Z - 1` with `Z ∈ V₀`, and
   `‖c‖ |η_S(Z)|_F^{1/2} ≤ Cb` for every local value `c` of `T₀` at `y`.
3. `q` is continuous, since the conjugation map has a strict derivative
   (`adjointConjugationMap_submersive`), and it is open at every point
   (`image_mem_nhds_of_isTestPushforward`). So `O = j(q(GL_n(F) × Y))` is a neighbourhood of
   `s`, where `j` translates `GL_n(F)` to the coset of `s`.
4. Let `i g = j(q(z))` with `z = (u, y)` and `y ∈ Y`, and let `c` be a character value of `ρ` at
   `g`. The module `Langlands.BaseChange.CompactCharacterBound.PointwiseDescent` moves `c` to a
   local value of the character of `π` at `i g`, then of the translated distribution at
   `q(z)`, then of `T` at `y`, and finally of `T₀` at `y`. Step 2 bounds `‖c‖ |η_S(Z)|_F^{1/2}`
   by `Cb`, where `y = exp Z - 1`.
5. `g = u (w s₀) u⁻¹` with `w = 1 + y = exp Z` in `S`. By `weylDiscriminant_conj` and step 2,
   `|D(g)|_F ≤ max(C₃, 0) |η_S(Z)|_F`. So `‖c‖ |D(g)|_F^{1/2} ≤ max(C₃, 0)^{1/2} Cb`.

`Real.sqrt` and the absolute value are nonnegative, so the constants combine by monotonicity.

### Near any point

`exists_nhds_characterBound_of_point` gives, for each `x ∈ GL_n(F)`, a neighbourhood `W` of
`x` and a constant bounding `‖c‖ |D(g)|_F^{1/2}` for `g ∈ W`. The closure of the conjugacy
class of `i x` contains an adjoint semisimple `s` (`exists_isCyclicGLSemisimple_mem_conjugacyClosure`).
Take `O` from the previous step, and `a ∈ H` with `a (i x) a⁻¹` in the interior of `O`. Write
`a = i a₀`. Then `W` is the preimage of the interior of `O` under `y ↦ i(a₀ y a₀⁻¹)`. For
`g ∈ W` and a character value `c` of `ρ` at `g`, `c` is also a character value at
`a₀ g a₀⁻¹` (`HasCharacterValue.conjugate`), and `D(a₀ g a₀⁻¹) = D(g)`
(`weylDiscriminant_conj`).

### Globally

`compactCharacterBoundReduction` chooses `W x` and `C x` for every `x`, takes a finite subcover
`W x₁, …, W x_k` of `K` (`IsCompact.elim_nhds_subcover`), and uses the constant
`|C x₁| + ⋯ + |C x_k|`.
