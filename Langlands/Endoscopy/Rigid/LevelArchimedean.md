# `H²(Γ, u_{E/F,n})` for archimedean `F`

`Langlands/Endoscopy/Rigid/LevelArchimedean.lean`, namespace `Langlands.Endoscopy.Rigid`.

The file proves the archimedean case of
`Langlands.Endoscopy.Rigid.LevelSecondCohomologyStatement` (file
`Langlands/Endoscopy/Rigid/GerbeStatement.lean`): for `F ≅ ℝ` or `F ≅ ℂ`, a separable closure
`K` of `F` and a level `i = (E/F, n)`, both conjuncts of the statement hold, with the archimedean
local invariant (`0` on the zero class of `H²(Γ, Kˣ)` and `1/2` on every other class). This is
the archimedean part of Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016), proof of Theorem 3.1, where `H²(Γ, u_{E/F,n})` is computed through the pairing with the
characters `a · N_{E/F}` of `u_{E/F,n}`.

It uses the cocycle dictionary of `Langlands.Endoscopy.Rigid.LevelCocycles` (`cocycleOfFun`,
`isTwoCoboundary_iff`, `hasInvariant_iff`, `hasInvariant_zero_of_isTwoCoboundary`,
`hasInvariant_one`, `levelCharacter_smul`), the description of the equivariant characters of
`u_{E/F,n}` in `Langlands.Endoscopy.Rigid.ClassMap.Characters` (`exists_eq_levelCharacter`,
`levelRDelta`) and the archimedean Galois theory of `Langlands.Endoscopy.Rigid.ArchimedeanGalois`.

## Route

Kaletha's proof derives both conjuncts from Tate–Nakayama local duality. Here the archimedean
case is done by hand. For `F ≅ ℝ` the group `Γ = {1, c}` has order two, and for `F ≅ ℂ` it is
trivial. For a group of order two, a `2`-cocycle is a coboundary exactly when the single element
`c(s, s) c(1, 1)` is a norm. Both conjuncts then reduce to the fact that `-1` is not a norm
`z z̄` from `ℂˣ`. Cup products and local duality are not used.

## Groups of order two

Section `OrderTwo`: `G` is a topological group, `A` a commutative group with a multiplicative
`G`-action, and `IsTwoCocycle`/`IsTwoCoboundary` are the inhomogeneous conditions of
`Langlands/Endoscopy/Rigid/Gerbe.lean`.

- `IsTwoCocycle.apply_one_left hc h : c 1 h = c 1 1` and
  `IsTwoCocycle.apply_one_right hc g : c g 1 = g • c 1 1` are the cocycle identity at
  `(1, 1, h)` and `(g, 1, 1)`.
- `orderTwoValue s c := c s s * c 1 1`.
- `IsTwoCocycle.smul_orderTwoValue hc hs : s • orderTwoValue s c = orderTwoValue s c` for
  `s * s = 1` (the cocycle identity at `(s, s, s)`).
- `isTwoCoboundary_iff_orderTwoValue [DiscreteTopology G] hG hs1 hs hc :
  IsTwoCoboundary c ↔ ∃ b, orderTwoValue s c = s • b * b`, for `G = {1, s}` with `s ≠ 1`,
  `s * s = 1`. This is `H²(G, A) ≅ A^s / (1 + s)A` made explicit. If `c` is the coboundary of
  `b`, then `orderTwoValue s c = s • b(s) * b(s)`. Conversely, if `c(s, s) c(1, 1) = s • β * β`,
  then `c` is the coboundary of the `1`-cochain `1 ↦ c(1, 1)`, `s ↦ β`. The four values of
  `(σ, τ)` are checked using `apply_one_left` and `apply_one_right`.
- `isTwoCoboundary_of_forall_eq_one hG c`: over the trivial group every `2`-cochain is a
  coboundary (of the constant cochain `c(1, 1)`).
- `orderTwoCocycle s t` is the cochain with value `t` at `(s, s)` and `1` elsewhere.
  `isTwoCocycle_orderTwoCocycle hG hs1 hs ht` shows it is a cocycle when `s • t = t`.
  `orderTwoValue_orderTwoCocycle hs1 t` shows that its `orderTwoValue` is `t`, and
  `map_orderTwoCocycle s t χ` that its push-forward along `χ` is `orderTwoCocycle s (χ t)`.

## The archimedean case

Section `Archimedean`: `F K : Type u` are fields with `[Algebra F K] [IsSepClosure F K]`, and
`conj e` (for `e : F ≃+* ℝ`) is the nontrivial element of `Γ` from `ArchimedeanGalois`.

- `charZero_of_archimedean hF : CharZero K` and `card_eq_two_of_real e : Nat.card Γ = 2`.
- `conj_smul_units_of_pow_eq_one e hk hx : conj e • x = x⁻¹` for a root of unity `x : Kˣ`.
- `not_isTwoCoboundary_of_orderTwoValue_eq_neg_one e hf h`: a `Kˣ`-valued `2`-cocycle `f` with
  `f(c, c) f(1, 1) = -1` is not a coboundary. By `isTwoCoboundary_iff_orderTwoValue` this would
  make `-1 = c(β) β`, which `ArchimedeanGalois.mul_conj_ne_neg_one` excludes.

**Duality.** `isTwoCoboundary_iff_forall_hasInvariant_of_archimedean hF hinv hc` holds for any
local invariant `inv` (`IsLocalInvariant F K inv`) and any finite commutative group `A` (in
universe `u`) with a multiplicative `Γ`-action. It says that a `2`-cocycle `c : Γ → Γ → A` is a
coboundary if and only if `HasInvariant inv (fun σ τ => χ (c σ τ)) 0` for every homomorphism
`χ : A →* Kˣ` with `χ (σ • a) = σ • χ a`. The forward direction is
`hasInvariant_zero_of_isTwoCoboundary`. For `F ≅ ℂ` the converse is
`isTwoCoboundary_of_forall_eq_one`. For `F ≅ ℝ` it is `isTwoCoboundary_of_forall_hasInvariant_of_real`:

1. Suppose `α = c(c, c) c(1, 1)` is not of the form `c(b) b`. Then its image in the finite
   abelian group `A / ν(A)`, where `ν(b) = c(b) b`, is nontrivial. Since `K` is algebraically
   closed of characteristic zero, it has enough roots of unity, so
   `CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity` gives a character `φ` of `A / ν(A)`
   with `φ(α) ≠ 1`.
2. Put `χ = φ ∘ (A → A / ν(A))`. Then `χ(c(b)) χ(b) = 1`, and `χ` takes values in roots of
   unity, on which `c` acts by inversion. Hence `χ` is Galois-equivariant.
3. `α` is fixed by `c`, so `χ(α)² = χ(c(α)) χ(α) = 1`. With `χ(α) ≠ 1` this gives `χ(α) = -1`.
4. The push-forward `χ ∘ c` has `orderTwoValue` equal to `χ(α) = -1`, so it is not a coboundary.
   By `isTwoCoboundary_iff`, `hasInvariant_iff` and `IsLocalInvariant.eq_zero_iff` its invariant
   is then nonzero, against the hypothesis.

**The level module.**

- `smul_levelU_eq_self_of_real e i σ x`: for `F ≅ ℝ`, `Γ` acts trivially on
  `u_{E/F,n}(K) = R_{E/F}[n](K) / μ_n(K)`. For `f ∈ R_{E/F}[n]`, the quotient `c(f)⁻¹ f` is the
  constant `f(c) f(1)`, which lies in `μ_n`, because `c` inverts `n`-th roots of unity and
  permutes `Γ_{E/F}`, which has at most two points.
- `exists_hasInvariant_half_of_real e hhalf i a ha ζ hζ hζa`: let `inv` take every nonzero class
  to `1/2`, and let `ζ ∈ μ_n(K)` satisfy `ζ^a = -1`. Then
  `orderTwoCocycle (conj e) t` is a `2`-cocycle of `u_{E/F,n}` whose push-forward under
  `levelCharacter i a ha` (the character `a · N_{E/F}`) has invariant `1/2`. Here `t` is the class
  of `levelRDelta i 1 ζ` (the function `ζ` at the identity coset and `1` elsewhere), so
  `levelCharacter i a ha t = ζ^a = -1`. The push-forward is `orderTwoCocycle (conj e) (-1)`,
  which is not a coboundary, so its class is nonzero.
- `eq_rationalClass_half_of_two_nsmul hq hq0`: a nonzero `q ∈ ℚ/ℤ` with `2 • q = 0` is the class
  of `1/2`.

**The two conjuncts.** `levelSecondCohomology_of_archimedean hF hinv hhalf i` proves both
conjuncts of `LevelSecondCohomologyStatement` at the level `i`, for a local invariant `inv` whose
nonzero values are `1/2`.

- *First conjunct.* Every equivariant character of `u_{E/F,n}` is some `levelCharacter i a ha`
  (`exists_eq_levelCharacter`). The conjunct is therefore the duality theorem above with
  `A = u_{E/F,n}`.
- *Second conjunct.* Let `d = gcd(n, [Γ : Γ_E])` and `d • q = 0`, and take the character
  `(n/d) · N_{E/F}`. For `q = 0` the constant cocycle `1` works (`hasInvariant_one`). For `F ≅ ℂ`,
  `d = 1`, so `q = 0`. For `F ≅ ℝ`, `d` divides `|Γ| = 2`. A nonzero `q` forces `d = 2`, hence `n`
  is even and `q = 1/2`. Then `ζ = ζ_n^{n/2} = -1` is the needed root for
  `exists_hasInvariant_half_of_real`, since `(ζ_n)^{n/2} = -1` for a primitive `n`-th root of
  unity `ζ_n`.

`levelSecondCohomology_archimedean hF i` is the same statement with `inv` the archimedean
invariant in the form written in `LevelSecondCohomologyStatement`,
`fun y => if y = 0 then 0 else rationalClass (1 / 2)`, which is a local invariant by
`IsLocalInvariant.archimedean`.
