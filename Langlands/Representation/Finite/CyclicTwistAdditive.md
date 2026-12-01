# Additive functions on representations of a cyclic group invariant under its automorphisms

`Langlands/Representation/Finite/CyclicTwistAdditive.lean`, namespaces `Langlands.FiniteRep`
(the statement and the theorem) and `Langlands.FiniteRep.CyclicTwist` (the proof).

## Statement

Let `Λ` be a field and `G` a finite cyclic group. Let `f` be a real-valued function on the
representations of `G` over `Λ` (Mathlib's `Rep`), such that

- `f` is additive on short exact sequences: `f(X₂) = f(X₁) + f(X₃)` for every short exact
  sequence `0 → X₁ → X₂ → X₃ → 0` with `X₂` finite-dimensional;
- `f` is invariant under automorphisms of `G`: `f(Rep.res α M) = f(M)` for every automorphism
  `α` of `G` and every finite-dimensional representation `M`, where `Rep.res α M` is `M` with
  `g` acting as `α(g)`;
- `f(Λ[G ⧸ K]) = 0` for every subgroup `K` of `G`, where `Λ[G ⧸ K]` is the permutation
  representation on the functions `G ⧸ K → Λ`, `(g · F)(y) = F(g⁻¹ y)` (the Library's `funRep`
  of the trivial representation on `Λ`).

Then `f(M) = 0` for every finite-dimensional representation `M` of `G` over `Λ`.

```lean
def CyclicTwistInvariantVanishingStatement : Prop :=
  ∀ (Λ : Type v) [Field Λ] (G : Type u) [Group G] [Finite G] [IsCyclic G]
    (f : Rep.{max u v} Λ G → ℝ),
    (∀ S : ShortComplex (Rep.{max u v} Λ G), S.ShortExact → FiniteDimensional Λ S.X₂.V →
      f S.X₂ = f S.X₁ + f S.X₃) →
    (∀ (α : G ≃* G) (M : Rep.{max u v} Λ G), FiniteDimensional Λ M.V →
      f (Rep.res α.toMonoidHom M) = f M) →
    (∀ K : Subgroup G, f (Rep.of (funRep (G ⧸ K) (Representation.trivial Λ G Λ))) = 0) →
    ∀ M : Rep.{max u v} Λ G, FiniteDimensional Λ M.V → f M = 0

theorem cyclicTwistInvariantVanishing : CyclicTwistInvariantVanishingStatement.{u, v}
```

The theorem `cyclicTwistInvariantVanishing` proves the statement for all universes `u` (of `G`)
and `v` (of `Λ`), with the representations in `Rep.{max u v}` as in
`Langlands.FiniteRep.ModularArtinInductionStatement`. The additivity hypothesis is the
Library's `Langlands.FiniteRep.ModularArtin.IsAdditive`, written out. There is no condition on
the characteristic of `Λ`: it may divide `|G|`. The hypotheses are used only on
finite-dimensional representations.

### Relation to the literature

Additivity means that `f` factors through a homomorphism `R_Λ(G) → ℝ` on the Grothendieck group
of finite-dimensional representations, and invariance means that this homomorphism factors
through the `Aut(G)`-coinvariants `R_Λ(G)_{Aut G}`. Since `ℝ` is a `ℚ`-vector space, the
statement says that the classes `[Λ[G ⧸ K]]` span `ℚ ⊗ R_Λ(G)_{Aut G}`.

For `Λ = ℚ`, Serre, *Linear Representations of Finite Groups*, §13.1, Theorem 29 (b) (p. 102),
shows that the character of a rational representation takes the same value at `x` and at `x^t`
for `t` prime to the order of `G`, so for cyclic `G` the group `Aut(G)` (the power maps
`x ↦ x^t`) acts trivially on `R_ℚ(G)`. Theorem 30 (p. 103) says that `ℚ ⊗ R_ℚ(G)` is spanned by
the characters of the permutation representations on `G ⧸ C`, `C` cyclic; for cyclic `G` every
subgroup is cyclic, and this is the statement above for `Λ = ℚ`. The statement for an arbitrary
field is derived here. Its proof follows the pattern of Serre's proof of Theorem 30'
(pp. 103–104): there, by induction, the values at the generators of a cyclic group are all equal
(they are conjugate under the Galois group of `ℚ(μ_m)/ℚ`) and the values at the other elements
vanish; here characters of `G` take the place of elements, and automorphisms of `G` that of the
Galois group.

## Proof

The final theorem is `CyclicTwist.eq_zero_of_twist_invariant`; `cyclicTwistInvariantVanishing`
only rearranges its arguments.

1. **Additive** (`sum_piRep`). An additive function vanishes on a zero representation
   (`eq_zero_of_subsingleton`), and by induction on `m`, using the short exact sequence
   `0 → V₀ → ∏_{i ≤ m} V_i → ∏_{i < m} V_{i+1} → 0`, its value on a finite product `piRep V` is
   the sum of its values on the factors.
2. **Lines** (`exists_eigenline`, `eq_zero_of_forall_lineRep`). Let `L` be a field over which
   `X ^ |G| - 1` splits. A generator `g` of `G` acting on a nonzero finite-dimensional
   representation `V` has minimal polynomial dividing `X ^ |G| - 1`, hence an eigenvalue in `L`
   and an eigenvector `v`; the line `L v` is stable under `G`, which acts on it by a character
   `χ : G →* Lˣ` (`exists_character_of_smul`). `lineRep χ` is the one-dimensional representation
   of `χ`. The short exact sequence `0 → lineRep χ → V → V ⧸ L v → 0` and induction on the
   dimension show that an additive function vanishing on every `lineRep χ` vanishes on every
   finite-dimensional representation.
3. **Twist** (`exists_mulEquiv_comp_eq_pow`, `res_lineRep`). Let `n = [G : ker χ]`, which is the
   order of `χ(g)` (`index_ker_eq_orderOf`). For `j` prime to `n`, the reduction map
   `(ℤ/|G|)ˣ → (ℤ/n)ˣ` is surjective (`ZMod.unitsMap_surjective`), so there is `a` prime to `|G|`
   with `a ≡ j mod n`; the power map `x ↦ x^a` is an automorphism `α` of `G` with
   `χ ∘ α = χ ^ j`. Restricting `lineRep χ` along `α` gives `lineRep (χ ∘ α)`.
4. **Eigenbasis** (`linearIndependent_powFun`, `piLineRepIsoFunRep`, `funRep_eq_sum_lineRep`).
   The functions `powFun χ j : q (ker χ) ↦ χ(q)^{-j}` on `G ⧸ ker χ`, `j < n`, are eigenvectors
   of `g` in `L[G ⧸ ker χ]` with the distinct eigenvalues `χ(g)^j`, hence linearly independent;
   as there are `n = |G ⧸ ker χ|` of them they form a basis, and `G` acts on `powFun χ j` by
   `χ ^ j`. So `L[G ⧸ ker χ] ≅ ⊕_{j < n} lineRep (χ ^ j)`, and an additive `f` satisfies
   `f(L[G ⧸ ker χ]) = Σ_{j < n} f(lineRep (χ ^ j))`.
5. **Split** (`eq_zero_of_splits`). This is the theorem over a field `L` over which
   `X ^ |G| - 1` splits. By step 2 it suffices to show `f(lineRep χ) = 0`, which is proved by
   strong induction on `n = [G : ker χ]`. In the sum of step 4, whose value is `0` by the
   permutation hypothesis, the terms with `j` prime to `n` equal `f(lineRep χ)` by step 3 and
   the twist invariance. For the other `j`, the kernel of `χ ^ j` has index `< n`: for `j > 0`,
   `χ(g)^j` has order `n / gcd(n, j)` with `gcd(n, j) > 1`; for `j = 0`, `χ ^ 0` is trivial, of
   index `1`, and `n > 1` because `0` is prime to `1`. So these terms vanish by the induction
   hypothesis. Hence `φ(n) · f(lineRep χ) = 0` with `φ(n) > 0` (the
   residue `1 mod n` is prime to `n`).
6. **Descent** (`restrictRep`, `isAdditive_restrict`, `restrictFunRepIso`, `baseChangeRep`,
   `restrictBaseChangeIso`). For an arbitrary field `Λ`, let `L` be the splitting field of
   `X ^ |G| - 1` over `Λ`, a finite extension. Restriction of scalars `restrictRep Λ` turns a
   representation over `L` into one over `Λ`, on the type synonym `RestrictCarrier Λ V` of the
   underlying space with the `Λ`-module structure through `algebraMap Λ L`. It is exact and
   preserves finite dimension, so `V ↦ f(restrictRep Λ V)` is additive; it commutes with
   restriction along automorphisms of `G` (`restrictRep_res`); and a basis of `L` over `Λ` gives
   `restrictRep Λ (L[G ⧸ K]) ≅ Λ[G ⧸ K]^{[L : Λ]}` (`piFunEquiv`, `restrictFunRepIso`), on which
   `f` vanishes by step 1. Step 5 applied to `V ↦ f(restrictRep Λ V)` and to the base change
   `L ⊗_Λ M` (`baseChangeRep`) gives `f(restrictRep Λ (L ⊗_Λ M)) = 0`; since
   `restrictRep Λ (L ⊗_Λ M) ≅ M^{[L : Λ]}` (`restrictBaseChangeIso`, from a basis of `L` over
   `Λ`), step 1 gives `[L : Λ] · f(M) = 0`, so `f(M) = 0`.
