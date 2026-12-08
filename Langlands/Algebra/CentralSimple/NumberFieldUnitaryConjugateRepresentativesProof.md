# Rational representatives of everywhere locally unitarily conjugate similitudes: proof

Module: `Langlands.Algebra.CentralSimple.NumberFieldUnitaryConjugateRepresentativesProof`.

`Langlands.CentralSimple.numberFieldUnitaryConjugateRepresentatives` proves
`Langlands.CentralSimple.NumberFieldUnitaryConjugateRepresentativesStatement` in every
universe. The statement and its origin in Kottwitz's obstruction to rational representatives
in a stable conjugacy class are described on the page of
`Langlands.Algebra.CentralSimple.NumberFieldUnitaryConjugateRepresentativesStatement`. The
proof below does not use Galois cohomology. It works with the Gram parameters
`m_v = x_v τ_v(x_v)` of the local conjugators, finds a global symmetric element of the
centralizer of `γ` in all their local classes, and then applies Landherr's theorem
`Langlands.CentralSimple.numberFieldLandherr`.

## Algebraic lemmas

Let `σ` be an involution of a ring `A` (a `FirstKindInvolution`) and `C ∈ A` central.

- `commute_mul_involution_of_similitude`: if `C` is a unit, `δ = x⁻¹ g x` for units `g`, `x`,
  and `σ(g) g = σ(δ) δ = C`, then `x σ(x)` commutes with `g`. From `x δ = g x` one gets
  `σ(δ) σ(x) = σ(x) σ(g)`, and `δ σ(δ) = C`; hence
  `C σ(x) g = δ σ(δ) σ(x) g = δ σ(x) σ(g) g = C δ σ(x)`, so `σ(x) g = δ σ(x)` and
  `x σ(x) g = x δ σ(x) = g x σ(x)`.
- `involution_conj_mul_conj_of_commute`: if `σ(γ) γ = C` and `D σ(D)` commutes with `γ`, then
  `σ(D⁻¹ γ D) (D⁻¹ γ D) = C`. The inverse `σ(D⁻¹) D⁻¹` of `D σ(D)` also commutes with `γ`.
- `exists_unitary_conj_of_congruent`: if `δ = x⁻¹ g x`, `t` commutes with `g` and
  `D σ(D) = t (x σ(x)) σ(t)`, then `u = D⁻¹ t x` satisfies `u σ(u) = 1` and
  `δ = u⁻¹ (D⁻¹ g D) u`.

## Proof of the theorem

Write `F_v` for the completion at a place `v`, `τ_v` for the extension of `τ` to
`F_v ⊗[F] B`, and `g_v = 1 ⊗ γ`.

1. *Local Gram parameters.* The multiplier `c` is nonzero because `τ(γ) γ = c` and `γ` is a
   unit, and `τ_v(g_v) g_v = c`. At each place choose a unit `x_v` with
   `δ_v = x_v⁻¹ g_v x_v`, unitary when `δ_v` is unitarily conjugate to `g_v`. The unit
   `m_v = x_v τ_v(x_v)` is `τ_v`-symmetric and commutes with `g_v`
   (`commute_mul_involution_of_similitude`, using that `δ_v` and `g_v` have multiplier `c`).
   It equals `1` wherever `x_v` is unitary. The set `S` of finite places where `δ_v` is not
   unitarily conjugate to `g_v` is finite.
2. *Approximation.* `exists_symmetricCentralizer_approx` gives a nonzero `τ`-symmetric
   `s ∈ B` commuting with `γ` such that, at every infinite place and every place of `S`,
   `1 ⊗ s = t m_v τ_v(t)` with `t` a unit commuting with `g_v` (`1 ⊗ s` is a unit because `B`
   is a division algebra).
3. *A stable maximal subfield.* The elements `γ`, `τ(γ) = c γ⁻¹` and `s` commute pairwise and
   form a `τ`-stable set. `exists_stable_maximalSubfield` gives a field `P` with an embedding
   `ε : P → B` whose image contains them, `dim_E B = [P : E]²`, and an involution `σ` of `P`
   with `τ ∘ ε = ε ∘ σ`. Let `K` be the fixed field of `σ`; the element `p_s ∈ P` with
   `ε(p_s) = s` lies in `K`.
4. *Local classes in the fixed field.* For a unit `a` of `F_v ⊗[F] K`, let `U_v(a)` say that
   `ε_v(a) = t m_v τ_v(t)` for a unit `t` commuting with `g_v`. At each place take `a_v = 1`
   if `U_v(1)` holds, and otherwise `a_v = 1 ⊗ p_s`. Such a place is infinite or in `S`, so
   step 2 gives `U_v(a_v)`. At the finite places outside `S`, `m_v = 1` and `a_v = 1`.
5. *Norm classes.* With the unit `1` of `B` as twisting element, the Library's
   `unitaryEmbeddingNormObstruction` (which uses `dim_E B = [P : E]²`) turns the local
   equations `ε_v(a_v) = (t x_v) τ_v(t x_v)` into a scalar `d ∈ F^×` such that
   `d N(a_v)` is a norm from `F_v ⊗[F] E` at every place. The theorem
   `Langlands.ClassFieldTheory.Global.prescribedTensorNormClasses` then gives
   `z₀ ∈ K^×` with `1 ⊗ z₀ = a_v · q σ_v(q)` in `F_v ⊗[F] P` at every place. The setup of
   the fixed field (`quadratic_isAbelianGalois`, `fixedFieldAut`, `exists_norm_factor`)
   repeats the private lemmas of the same names in the module
   `Langlands.Algebra.CentralSimple.NumberFieldUnitaryEmbeddingClassProof`.
6. *A global element in all classes.* Put `y = ε(z₀)`, a nonzero `τ`-symmetric element of
   `B` commuting with `γ` (both lie in the commutative image of `ε`). With `Q = ε_v(q)`,
   which commutes with `ε_v(a_v)` and with `g_v`, one gets
   `1 ⊗ y = Q t m_v τ_v(t) τ_v(Q) = (Q t) m_v τ_v(Q t)`.
7. *Landherr's theorem.* Then `1 ⊗ y = (Q t x_v) τ_v(Q t x_v)` at every place, so
   `numberFieldLandherr` gives a unit `D` of `B` with `y = D τ(D)`. The conjugate
   `D⁻¹ γ D` has multiplier `c` by `involution_conj_mul_conj_of_commute`, and at every place
   `exists_unitary_conj_of_congruent`, applied to `1 ⊗ D`, gives a unitary `u` with
   `δ_v = u⁻¹ (1 ⊗ D⁻¹ γ D) u`.

The vanishing of the obstruction, which Kottwitz obtains from the triviality of `𝔎(I₀/F)`,
appears here in step 5: the norm condition holds with one scalar `d` at all places because
the local classes are taken inside the maximal subfield `P`, whose degree is the degree of
`B`.
