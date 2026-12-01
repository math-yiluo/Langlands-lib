# The Swan conductor `s(V)` as an integral over the upper ramification filtration

Laumon (1987), (2.1.2.4)–(2.1.2.5), p. 152. Notation is that of
`Langlands.Correspondence.Laumon.Slopes`: `K` is a nonarchimedean local field, `Ω` a separable
closure, `E = PadicAlgCl ℓ`, `G^v = localAbsoluteUpperRamificationGroup K Ω v`,
`P = localWildInertia K Ω`, a representation is `A : FiniteRepresentation E H` with
`f : H →* (Ω ≃ₐ[K] Ω)`, the groups act through `f`, `V_μ = slopeSummand f A μ`, and
`s(V) = ladicSwan f A = Σ_μ μ · dim V_μ`. Fixed vectors are the Library's
`fixedVectors A.representation ((G^v).comap f)`, written `V^{G^v}`.

The module proves, for `ℓ` invertible in the residue field of `K`
(`((ℓ : ℕ) : 𝓀[K]) ≠ 0`), `f` a topological embedding whose image contains `P`, and `A`
continuous (`IsLadicContinuous`) with a finite model (`IsLadicDefinedOverFiniteExtension`):

- for `v > 0`, `V^{G^v} = ⊕_{μ < v} V_μ`;
- hence `dim V - dim V^{G^v} = Σ_{μ ≥ v} dim V_μ`, and

  `s(V) = ∫_0^∞ (dim V - dim V^{G^v}) dv`;
- for `v > 0`, `G^v` acts on `V` through finitely many operators, each of order a power of the
  residue characteristic `p` of `K`.

The integral form does not refer to the slope decomposition, so it can be compared with the same
integral for another coefficient field: this is how the Swan conductor of an `ℓ`-adic
representation is compared with that of a reduction of a lattice modulo `ℓ`, where the
dimensions of the fixed spaces of `G^v` agree for every `v > 0`.

## Results and proofs

- `finsetSum_mul_eq_setIntegral`: for a finite set `s` of nonnegative reals and weights
  `d : ℝ → ℝ`, `Σ_{μ ∈ s} μ · d μ = ∫_{v > 0} Σ_{μ ∈ s, v ≤ μ} d μ dv` (the integral over
  `Set.Ioi 0` for Lebesgue measure). Proof: on `v > 0` the integrand is the sum of the
  indicator functions of the intervals `(0, μ]` with values `d μ`; integrate term by term
  (`integral_finsetSum`, `integral_indicator_const`) and use that `(0, μ]` has measure `μ`.
- `fixedVectors_upper_mono`: for `μ ≤ v`, `V^{G^μ} ≤ V^{G^v}`, since `G^v ≤ G^μ`
  (`localAbsoluteUpperRamificationGroup_antitone`). No hypothesis on `A` is needed.
- `slopeSummand_le_fixedVectors_upper`: for `v > 0` and `μ < v`, `V_μ ≤ V^{G^v}`. By the
  definition of `slopeSummand`: at `μ = 0`, `V_0 = V^P` and `G^v ≤ P`
  (`localAbsoluteUpperRamificationGroup_le_localWildInertia`); for `μ > 0`, `V_μ` lies in the
  vectors fixed by `G^{μ+}`, and `G^v ≤ G^{μ+}` (`localAbsoluteUpperRamificationGroup_le_upperPlus`);
  for `μ < 0`, `V_μ = 0`. No hypothesis on `A` is needed.
- `fixedVectors_upper_eq_iSup`: for `v > 0`, `V^{G^v} = ⨆_{μ < v} V_μ`. The inclusion `⊇` is
  the previous result. For `⊆`, write a fixed vector `x` as a sum `Σ_{μ ∈ T} x_μ` with
  `x_μ ∈ V_μ`, `T` the finite set of slopes (`slopesExact`: the slope set is finite and the
  `V_μ` form an internal direct sum). The summands are stable under `H` (`slopesExact`), so
  applying `g ∈ (G^v).comap f` and comparing components (`iSupIndep_iff_finsetSum_eq_imp_eq`)
  shows that every `x_μ` is fixed by `G^v`. For `μ ≥ v > 0`, `x_μ` is then fixed by `G^μ` as
  well, and `V_μ ⊓ V^{G^μ} = 0` (`slopesExact`), so `x_μ = 0`.
- `finrank_sub_finrank_fixedVectors_upper`: for `v > 0`,
  `dim V - dim V^{G^v} = Σ_{μ ∈ T, v ≤ μ} dim V_μ`, with `T` the finite set of slopes. Proof:
  by the previous result `V^{G^v}` is the sum of the `V_μ` with `μ ∈ T`, `μ < v`, and `V` the
  sum of all the `V_μ` with `μ ∈ T`. The dimension of a sum of independent submodules over a
  finite set is the sum of their dimensions (`Langlands.Plancherel.finrank_biSup_eq_sum`);
  split the sum over `T` into `μ < v` and `μ ≥ v`.
- `ladicSwan_eq_integral`: `s(V) = ∫_{v > 0} (dim V - dim V^{G^v}) dv`. Proof: the slopes are
  nonnegative, since `V_μ = 0` for `μ < 0` by definition. The finite sum defining `ladicSwan` is
  the sum over `T` (`finsum_eq_sum_of_support_subset`). Apply `finsetSum_mul_eq_setIntegral` with
  `d μ = dim V_μ`, and identify the integrands on `v > 0` by
  `finrank_sub_finrank_fixedVectors_upper`.
- `finite_image_upper`: for `v > 0`, the set of operators `A.representation h` with
  `f h ∈ G^v` is finite. Proof: `G^v ≤ P` for `v > 0`
  (`localAbsoluteUpperRamificationGroup_le_localWildInertia`), and the image of `P.comap f` is
  finite by the second clause of `WildImageFiniteStatement`, proved by `wildImageFinite`.
- `exists_pow_eq_one_of_mem_upper`: for `v > 0` and `f h ∈ G^v`, there is `a` with
  `A.representation h ^ (ringChar 𝓀[K]) ^ a = 1`. Proof: the first clause of
  `WildImageFiniteStatement` gives a finite Galois subextension `L` such that every `h' ∈ H`
  with `f h' ∈ P` acting trivially on `L` acts trivially on `V`. Since `f h ∈ P`
  and the fixing subgroup of `L` is an open neighbourhood of `1`,
  `Langlands.Ramification.Local.exists_pow_mem_of_mem_localWildInertia` gives `a` with
  `(f h) ^ p ^ a` in it, i.e. in the kernel of the restriction to `L`
  (`IntermediateField.restrictNormalHom_ker`); apply the first clause to `h ^ p ^ a`.

## Origin

Laumon defines `s(V) = Σ_λ λ · dim V_λ` ((2.1.2.5)) through the slope decomposition
`V = ⊕_λ V_λ` of (2.1.2.4), the `P`-module `V_λ` being purely of slope `λ`: `V_λ^{I^{(λ)}} = 0`
for `λ > 0` and `I^{(λ+)}` acts trivially on `V_λ` (Corollary (2.1.2.3)). Hence `G^v` fixes
exactly the summands of slope `< v`, and the integral formula is the rearrangement
`Σ_λ λ · dim V_λ = ∫_0^∞ Σ_{λ ≥ v} dim V_λ dv`. The facts on the slope decomposition are used in
the form of `Langlands.Henniart.Laumon.SlopesExactStatement` of
`Langlands.Correspondence.Laumon.Slopes`, through its proof `slopesExact` in
`Langlands.Correspondence.Laumon.SlopesProof`.

`finite_image_upper` and `exists_pow_eq_one_of_mem_upper` restate, for the groups `G^v`,
`v > 0`, Laumon's Lemme (2.1.2.2), p. 152: the wild inertia group `P`, a pro-`p` group, acts on
`V` through a finite quotient, which is then a `p`-group. They are used in the form of
`Langlands.Henniart.Laumon.WildImageFiniteStatement` of `Langlands.Correspondence.Laumon.Slopes`,
through its proof `wildImageFinite`.
