# The stable Casimir functions (Mœglin–Waldspurger IX.2.2)

Source: C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
chapter IX, §IX.2.1 (printed pp. 1001–1005) and §IX.2.2 (printed pp. 1005–1007); source id
`moeglin-waldspurger-2016-twisted-stabilization-2`.

The module `Langlands/Stabilization/Local/Archimedean/StableCasimir.lean` states, in terms of root
data, the computation behind MW's Proposition IX.2.2: the stable version of Arthur's operator of
the Casimir element is multiplication by the function `SC^G_M`. It contains definitions and two
statements and proves neither statement.

## The setting of MW IX.2.1–2.2

`G` is a quasi-split connected reductive group over `ℝ` with an inner twist (the twisted space is
`G` itself), `M` a Levi subgroup, `T` a maximal torus of `M`, `δ ∈ T(ℝ)` regular, `Ω` the Casimir
element and `d = a_M - a_G`. For `z` in the centre `Z(G)` of the enveloping algebra, Arthur's
operator `δ^G_M(δ, z)` is the operator of IX.1.2; its stable version is defined by the recursion
IX.2.1 (1), p. 1002,

  `Sδ^G_M(δ, z) = δ^G_M(δ, z) - ∑_{s ∈ Z(M̂)^Γ / Z(Ĝ)^Γ, s ≠ 1} i_M(G, G'(s)) Sδ^{G'(s)}_M(δ, z_{G'(s)})`,

where `G'(s)` is the endoscopic group whose dual is the connected centralizer of `s` in `Ĝ`, and
`i_M(G, G'(s))` is the coefficient of MW [II] 1.10.

For `d = 1` and inner twists MW define (p. 1005)

- (2) `C^G_M(δ) = -∑_{α ∈ Σ_G(T) - Σ_M(T)} |α|_{A_M}| (1 - α(δ))⁻¹ (1 - α(δ)⁻¹)⁻¹`, the function of
  IX.1.7, and
- (3) `SC^G_M(δ) = -∑_{α ∈ Σ_G(T) - Σ_M(T)} k_Ĝ(α̂)⁻¹ |α|_{A_M}| (1 - α(δ))⁻¹ (1 - α(δ)⁻¹)⁻¹`,

with `SC^G_M = 0` for `d ≥ 2`. Here `α̂` is the dual root of `α`, `β_*` is the restriction of a root
`β` of `Ĝ` to `Z(M̂)^Γ`, and `k_Ĝ(β)` is the integer with `β_* = ± k_Ĝ(β) β_{1,*}` for a fixed
`β₁` whose restriction is indivisible. The Proposition (p. 1005) says that for `d ≥ 1` the
operator `Sδ^G_M(δ, Ω)` is multiplication by `SC^G_M(δ)`. In the proof (p. 1006) MW observe that
`δ^G_M(δ, Ω')` is multiplication by `C^G_M(δ)` (IX.1.7) and, by induction, `Sδ^{G'(s)}_M(δ, Ω'_{G'(s)})`
is multiplication by `SC^{G'(s)}_M(δ)`, for suitable `Ω'` in `Ω + Sym(𝔷(𝔤))`; the Proposition is then
equivalent to the identity

  (4) `C^G_M(δ) = ∑_{s ∈ Z(M̂)^Γ / Z(Ĝ)^Γ} i_M(G, G'(s)) SC^{G'(s)}_M(δ)`.

## The model

All data are expressed through the root datum of `T`.

- `P : RootDatum ι X Y` with `X = X^*(T)` and `Y = X_*(T)` of finite rank and a finite set `ι` of
  roots: `P.root i` is a root `α_i` and `P.coroot i` its coroot `α_i^∨`.
- `θ : Y →+ Y` is the action of complex conjugation on the cocharacters of `T`.
- The complex dual torus is `T̂ = Hom(Y, ℂˣ)`, the type `Multiplicative Y →* ℂˣ`. The dual roots
  of `Ĝ` are the coroots: `α̂_i(s) = s(α_i^∨)`. Complex conjugation acts on `T̂` by `s ↦ s ∘ θ`.
- `J : Set ι` is the set `Σ_M(T)` of roots of `M`. For a set of roots `R ⊇ J` write `G_R` for the
  group with maximal torus `T`, roots `R` and Levi subgroup `M`; the group `G` is `G_R` for `R` the
  set of all roots.
- `dualFixedCentre P θ R` is `Z(Ĝ_R)^Γ`: the points of `T̂` on which every `α̂_i`, `i ∈ R`, is trivial
  and which are fixed by complex conjugation. For `R = J` it is `Z(M̂)^Γ`.
- `IsLeviRootSet P θ J` says that `J` is the set of roots whose dual root has finite order on
  `Z(M̂)^Γ`, that is, is trivial on its identity component: `M̂` is the centralizer of
  `(Z(M̂)^Γ)°` in `Ĝ`, which expresses that `M` is a Levi subgroup.
- `endoscopicRootSet P R s` is `R(s) = {α ∈ R | α̂(s) = 1}`, the roots of the endoscopic group
  `G'(s)` of `G_R` for `s ∈ Z(M̂)^Γ`; `M` is a Levi subgroup of `G'(s)`. The endoscopic groups of
  `G'(s)` that the recursion reaches are again of this form.
- `endoscopicIndex P θ R s` is `i_M(G_R, G'(s))`: the inverse of the order of
  `Z(Ĝ'(s))^Γ / Z(Ĝ_R)^Γ` if this group is finite (`G'(s)` elliptic), and `0` otherwise. As MW note
  on p. 1007, the Galois action on `Z(Ĝ'(s))` agrees with the action on `Z(M̂)`, so `Z(Ĝ'(s))^Γ` is
  `dualFixedCentre P θ (R(s))`. The index of a subgroup of infinite index is `0` in Mathlib
  (`Subgroup.relIndex`), and `0⁻¹ = 0`, which gives the value `0` for nonelliptic `G'(s)`.
- `dualSplitRank P θ R` is `a_{G_R} = dim Z(Ĝ_R)^Γ`, the rank of the character group
  `X^*(Z(Ĝ_R)^Γ) = Y / (∑_{i ∈ R} ℤ α_i^∨ + (θ - 1) Y)`; it equals `dim 𝔞_{G_R}`. The condition
  `d = 1` is `dualSplitRank P θ J = dualSplitRank P θ R + 1`.
- `stableRootIndex P θ J R i` is `k_{Ĝ_R}(α̂_i)`, defined as the number of
  `t ∈ Z(M̂)^Γ / Z(Ĝ_R)^Γ` with `α̂_i(t) = 1`: the index of `Z(Ĝ_R)^Γ` in
  `{t ∈ Z(M̂)^Γ | α̂_i(t) = 1} = dualFixedCentre P θ (insert i J)`. MW identify
  `Z(M̂)^Γ / Z(Ĝ_R)^Γ` with `ℂˣ` through `s ↦ β₁(s)` (p. 1006); under this identification
  `α̂_{i,*} = ± k β_{1,*}` is `t ↦ t^{±k}`, whose kernel has `k` elements, so the definition agrees
  with MW's integer. The definition does not refer to the choice of `β₁`.
- `rootCasimirFactor P δ i` is `(1 - α_i(δ))⁻¹ (1 - α_i(δ)⁻¹)⁻¹` for `δ ∈ T(ℂ) = Hom(X, ℂˣ)`, the
  type `Multiplicative X →* ℂˣ`. For inner twists `α(δ)` is the value of the root at `δ` (MW
  p. 1005).
- `innerCasimirFunction P θ J R δ H` is `C^{G_R}_M(δ)` of (2) and `stableCasimirFunction P θ J R δ H`
  is `SC^{G_R}_M(δ)` of (3), both `0` unless `d = 1`. The weight `|α|_{A_M}|` is written `|H(α)|` for
  `H ∈ 𝔞_T = Hom(X, ℝ)` (the type `X →+ ℝ`). For `d = 1` the restriction of a root to `𝔞_M` lies in
  the dual of the line `𝔞_M ∩ 𝔞_G^⊥`, so MW's `|α|_{A_M}|` is `|α(H)|` for a unit vector `H` of this
  line; the statements hold for every `H`.
- `dualCentreQuotient P θ J R` is the group `Z(M̂)^Γ / Z(Ĝ_R)^Γ`. Its elements are represented by
  `Quotient.out`; every summand below depends only on the class, because `R(s)` and the indices only
  involve the values `α̂_i(s)` for `i ∈ R`, which are trivial on `Z(Ĝ_R)^Γ`.

## The statements

- `CasimirDecompositionStatement` is the identity (4) for every `R ⊇ J`:
  `innerCasimirFunction P θ J R δ H = ∑ᶠ q, endoscopicIndex P θ R q.out * stableCasimirFunction P θ J (R(q.out)) δ H`,
  for every `δ` and `H`. MW's (4) is the case `R` = all roots; the identity for the other `R` is
  (4) for the groups `G_R`, which the induction uses. No hypothesis `d ≥ 1` is needed: for `d ≠ 1`
  both sides vanish.
- `StableCasimirStatement` is the Proposition at the level of functions. Let `𝓡` be a family of root
  sets containing `J` and stable under `R ↦ R(s)` for `s ∈ Z(M̂)^Γ` (for MW the sets reached from the
  set of all roots), and let `Sδ : Set ι → ℂ` satisfy, for every `R ∈ 𝓡`,
  `Sδ(R) = C^{G_R}_M(δ) - ∑_{q ≠ 1} i_M(G_R, G'(q.out)) Sδ(R(q.out))`, the recursion IX.2.1 (1) at
  `z = Ω` once `δ^{G_R}_M(δ, Ω)` is replaced by `C^{G_R}_M(δ)` (IX.1.7). Then `Sδ(R) = SC^{G_R}_M(δ)`
  for every `R ∈ 𝓡`.
- `StableCasimirPropositionStatement` is the conjunction of the two.

The operator form of the Proposition, with `Sδ^G_M(δ, z)` defined on the enveloping algebras of the
groups `G'(s)`, is not stated here. At the level of Lie algebras the Library records the symbol of
`δ^G_M(γ, z)` as `RealLeviDatum.arthurSymbol` and its value at the Casimir element as
`RealLeviDatum.casimirConstant` (module `Langlands/Stabilization/Local/Archimedean/ArthurCasimir.lean`,
statement `ArthurCasimirStatement`, MW IX.1.7); for inner twists `σ = Ad γ` with `γ` in the torus,
every orbit length `n_α` is `1` and `casimirConstant` is MW's `C^G_M(γ)` of (2).

## Why they hold

The argument is MW's, pp. 1006–1007, in terms of the groups of characters. Write `Z_R` for
`dualFixedCentre P θ R`; it is the group of homomorphisms `Y / N_R → ℂˣ`, where
`N_R = ∑_{i ∈ R} ℤ α_i^∨ + (θ - 1) Y`. Since `ℂˣ` is divisible, `Hom(-, ℂˣ)` is exact on finitely
generated abelian groups, characters separate points, and `Hom(A, ℂˣ)` is finite exactly when `A`
is finite. Hence for `R' ⊆ R` the quotient `Z_{R'} / Z_R ≅ Hom(N_R / N_{R'}, ℂˣ)` is finite exactly
when `dualSplitRank P θ R' = dualSplitRank P θ R`.

1. Ellipticity. If `i_M(G_R, G'(s)) ≠ 0`, then `Z_{R(s)} / Z_R` is finite, so `G'(s)` and `G_R` have
   the same `d`.
2. Finiteness of the root kernels. Let `d = 1` and `i ∈ R ∖ J`. By `IsLeviRootSet`, `α_i^∨` has
   infinite order in `Y / N_J`, so `N_J + ℤ α_i^∨` and `N_R` both have rank one more than `N_J`, and
   `N_R / (N_J + ℤ α_i^∨)` is finite. Hence `k_i = stableRootIndex P θ J R i`, the order of
   `Z_{J ∪ {i}} / Z_R`, is finite and positive.
3. The identity (4). For `d ≠ 1` both sides vanish by step 1. For `d = 1`, both sides are sums over
   the roots `α_i`, `i ∈ R ∖ J`, of multiples of `|H(α_i)| (1 - α_i(δ))⁻¹ (1 - α_i(δ)⁻¹)⁻¹`, and it
   suffices to compare the coefficients (MW (5)): `1 = ∑ i_M(G_R, G'(s)) k_{Ĝ'(s)}(α̂_i)⁻¹`, the sum
   over the classes `s` with `α̂_i(s) = 1`. There are `k_i` such classes. For each of them
   `Z_R ⊆ Z_{R(s)} ⊆ Z_{J ∪ {i}}`, so `i_M(G_R, G'(s))⁻¹ · k_{Ĝ'(s)}(α̂_i) = k_i` by
   multiplicativity of the index, and `G'(s)` has `d = 1` by step 1. The sum is `k_i · k_i⁻¹ = 1`.
   (MW compute the same terms as `l(ζ)⁻¹` and `k / l(ζ)` through `Z(M̂)^Γ / Z(Ĝ)^Γ ≅ ℂˣ`.) Only the
   classes in the finite kernels of the `α̂_i` contribute, so the sum has finite support.
4. The Proposition. By induction on the number of elements of `R ∈ 𝓡`: for `q ≠ 1` some `α̂_i`,
   `i ∈ R`, is nontrivial on `q.out`, so `R(q.out)` is a proper subset of `R` in `𝓡` and
   `Sδ(R(q.out)) = SC^{G'(q.out)}_M(δ)` by induction. The term `q = 1` of (4) is `SC^{G_R}_M(δ)`
   (`R(q.out) = R` and the index is `1`), and (4) turns the recursion into `Sδ(R) = SC^{G_R}_M(δ)`.
