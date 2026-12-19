# Every automorphism of a connected linear algebraic group fixes a Borel subgroup

Module `Langlands.GroupScheme.Absolute.AutomorphismStableBorelProof`, namespace
`Langlands.GroupScheme`.

## Result

- `automorphismStableBorel : AutomorphismStableBorelStatement.{u}` — proves the statement
  `AutomorphismStableBorelStatement` of `Langlands.GroupScheme.Absolute.AutomorphismStableBorelStatement`:
  for a smooth affine group scheme `H` with connected underlying space over an algebraically
  closed field `K` and an automorphism `α` of `H`, there are a Borel subgroup `b : B ⟶ H` and an
  endomorphism `γ` of `B` with `γ ≫ b = b ≫ α.asIso.hom`.

## Source

R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. 80 (1968),
Theorem 7.2 and Lemma 7.3 (printed pp. 49–50). Steinberg deduces 7.2 from 7.3 as follows: if
`B` is a Borel subgroup, so is `α(B)`, hence `y α(B) y⁻¹ = B`; Lemma 7.3 applied to `int(y) ∘ α`,
which fixes `B`, writes `y⁻¹ = x b y α(x)⁻¹ y⁻¹` with `x ∈ H`, `b ∈ B`, and then `α` fixes
`x B x⁻¹`. The last step of
the proof below is this argument. For Lemma 7.3 Steinberg reduces to a semisimple group and uses
roots; the formalization instead uses weight spaces of a cocharacter and needs neither
reductivity nor a finite order of `α`.

## Proof

1. `AutomorphismStableBorel.exists_isBorelSubgroup_weightSpace_nonneg_le` gives a Borel subgroup
   `iB : B ⟶ H`, a split torus `t : T ⟶ B` such that `t ≫ iB` is a maximal torus of `H`, and a
   cocharacter `ν` of `T` whose nonnegative weight spaces on `Lie(H)` lie in `Lie(B)`.
2. `iB ≫ α` is again a Borel subgroup (`IsBorelSubgroup.comp_iso`); conjugacy of Borel subgroups
   (`borelConjugacy`) gives a rational point `g` and `φ : B ≅ B` with
   `(iB ≫ α) ≫ int(g) = φ ≫ iB`.
3. `t` is a maximal torus of `B` (`IsMaximalTorus.of_comp`), and so is `t ≫ φ`
   (`IsMaximalTorus.comp_iso`); conjugacy of maximal tori in `B` (`maximalTorusConjugacy`) gives
   a rational point `b₁` of `B` and `ψ : T ≅ T` with `(t ≫ φ) ≫ int(b₁) = ψ ≫ t`.
4. Put `c = iB(b₁) · g`, `σ = α ≫ int(c)` (the automorphism `y ↦ c α(y) c⁻¹`) and
   `f₂ = φ ≫ int(b₁)`. Using `innerIso_mul_hom` and `comp_innerIso_hom_comp` (inner
   automorphisms are natural along homomorphisms), `f₂ ≫ iB = iB ≫ σ` and
   `ψ ≫ (t ≫ iB) = (t ≫ iB) ≫ σ`: `σ` stabilizes `B` and `T`.
5. `exists_cocharacter_weightSpace_stable`
   (`Langlands.GroupScheme.Absolute.AveragedCocharacterWeights`) applied to `σ`, `ψ` and `ν`
   gives a cocharacter `κ` of `T` such that `dσ` preserves every weight space of `κ ≫ t ≫ iB`,
   and such that the weight-zero space of `κ` lies in every `dσ`-stable subspace containing the
   nonnegative weight spaces of `ν`. The image of `Lie.targetMapLinear iB K` is such a subspace:
   it is `dσ`-stable because `iB ≫ σ = f₂ ≫ iB` (`Lie.targetMapLinear_comp`).
6. `TwistedConjugation.denseRange_twistedConjugation` with the cocharacter `κ ≫ t` of `B` shows
   that `(x, b) ↦ x · iB(b) · σ(x)⁻¹` has dense range, and
   `TwistedConjugation.exists_eq_of_denseRange` then gives rational points `x` of `H` and `b` of
   `B` with `x · iB(b) · σ(x)⁻¹ = c⁻¹`.
7. Since `σ(x) = c α(x) c⁻¹` (`comp_innerIso_hom`), this says `x · iB(b) · c = α(x)`. The Borel
   subgroup `iB ≫ int(x)` (again `IsBorelSubgroup.comp_iso`) and the endomorphism
   `γ = f₂ ≫ int(b)` of `B` satisfy
   `γ ≫ iB ≫ int(x) = iB ≫ α ≫ int(x · iB(b) · c) = iB ≫ α ≫ int(α(x)) = (iB ≫ int(x)) ≫ α`,
   the last step by naturality of inner automorphisms along `α`.
