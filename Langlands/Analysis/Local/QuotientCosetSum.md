# Integrals over `H \ G` of right `K`-invariant functions as finite sums

`Langlands.Analysis.Local.QuotientCosetSum` proves
`quotientCosetSum : QuotientCosetSumStatement`, together with the lemmas it collects.

## Setting

`G` is a topological group with subgroups `H` and `K`, and `LeftQuotient H` is the space `H \ G`
of cosets `H g` with the quotient topology (module `Langlands.Group.LeftQuotient`); `H g` is
written `Quotient.mk _ g`. From `Langlands.Analysis.Local.QuotientCosetVolume`, for `x ∈ G`:

- `cosetSet K x = {g ∈ G | x⁻¹ g ∈ K}` is the coset `x K`;
- `conjugateIntersection H K x = {h ∈ H | x⁻¹ h x ∈ K}` is the intersection `H ∩ x K x⁻¹`;
- `cosetImage H K x` is the image of `x K` in `H \ G`.

A measure `ν` on `H \ G` is *compatible* with measures `μG` on `G` and `μH` on `H`
(`IsCompatible H μG μH ν`, module `Langlands.Analysis.Local.QuotientMeasure`) when it is nonzero,
regular and right-invariant and the Weil integral formula holds for continuous compactly supported
functions. `μ.real S` is the measure of `S` as a real number (`0` if it is infinite).

From `Langlands.TraceFormula.AbstractSimpleWeightedStatement`: for `δ ∈ G`, `C_δ` is its
centralizer (`twistedCentralizer (MonoidHom.id G) δ`); for a character `ω : G → Circle` trivial on
`C_δ` and `f : G → ℂ`, `weightedOrbitFunction ω δ hω f` is the function
`C_δ x ↦ ω(x) f(x⁻¹ δ x)` on `C_δ \ G`, and `weightedOrbitalIntegral ω δ hω ν f` is its Bochner
integral `∫_{C_δ \ G} ω(x) f(x⁻¹ δ x) dν(x)` against a measure `ν` on `C_δ \ G`. The Library's
`κ`-orbital integral `kappaOrbitalIntegral` of `Langlands.BaseChange.CyclicInductionTransfer` is
this integral for `ω = κ ∘ det` on `GL_n(F)`.

## Statement

`QuotientCosetSumStatement` (universe of `G`) is the conjunction of:

1. **Finite covers.** If `K` is open, `Q ⊆ G` is compact, `P` is a predicate on `G`, `R ⊆ G`, and
   for every `g ∈ Q` with `P g` the coset `H g` lies in `cosetImage H K x` for some `x ∈ R`, then
   there is a finite `S ⊆ R` such that the sets `cosetImage H K x` (`x ∈ S`) are pairwise disjoint
   and for every `g ∈ Q` with `P g` the coset `H g` lies in one of them
   (`exists_finset_pairwiseDisjoint_cosetImage`).
2. **Finite sums.** Let `K` be compact and open, `ν` a measure on `H \ G` finite on compact sets,
   and `φ : H \ G → ℂ` with `φ(H g k) = φ(H g)` for `g ∈ G`, `k ∈ K`. If `S ⊆ G` is finite, the
   sets `cosetImage H K x` (`x ∈ S`) are pairwise disjoint and `φ` vanishes outside their union,
   then `∫ φ dν = ∑_{x ∈ S} φ(H x) · ν(cosetImage H K x)` (`integral_eq_sum_cosetImage`).
3. **Volumes.** Let `G` carry its Borel structure, `H` be closed, `μH` be a right-invariant measure
   on `H` that is positive on nonempty open sets and finite on compact sets, `ν` be compatible with
   `μG` and `μH`, and `K` be compact and open. Then `μH(H ∩ x K x⁻¹) > 0` and
   `ν(cosetImage H K x) = μG(x K) / μH(H ∩ x K x⁻¹)`
   (`measureReal_conjugateIntersection_pos`, `measureReal_cosetImage_eq_div`).
4. **Translates.** For a left-invariant measure `μG`, `μG(x K) = μG(K)` (`measureReal_cosetSet`).
5. **Weighted orbital integrals.** Let `K` be compact and open, `ω` trivial on `K` and on `C_δ`,
   and `f` invariant under conjugation by `K` (`f(k⁻¹ y k) = f(y)`). Let `S ⊆ G` be finite such
   that the sets `cosetImage C_δ K x` (`x ∈ S`) are pairwise disjoint, and such that
   `f(g⁻¹ δ g) ≠ 0` only if `x⁻¹ c g ∈ K` for some `x ∈ S` and `c ∈ C_δ` (that is,
   `g ∈ C_δ S K`). Then for every measure `ν` on `C_δ \ G` finite on compact sets,
   `∫_{C_δ \ G} ω(g) f(g⁻¹ δ g) dν(g) = ∑_{x ∈ S} ω(x) f(x⁻¹ δ x) · ν(cosetImage C_δ K x)`
   (`weightedOrbitalIntegral_eq_sum`).

The module also proves `cosetImage_eq_or_disjoint` (the images of `x K` and `y K` are equal or
disjoint), `apply_eq_of_mem_cosetImage` (a right `K`-invariant function on `H \ G` is constant on
the image of `x K`), `isCompact_cosetImage`, `mem_cosetImage_self` (`H x` lies in the image of
`x K`) and `weightedOrbitFunction_mul_right` (the weighted orbit function is invariant under right
translation by `K` under the hypotheses of part 5).

## Proof

Images of cosets. If `H g` lies in the images of both `x K` and `y K`, then `h₁ g = x k₁` and
`h₂ g = y k₂` with `h_i ∈ H`, `k_i ∈ K`; then `y⁻¹ h₂ h₁⁻¹ x = k₂ k₁⁻¹ ∈ K`, and from this each
image is contained in the other. A right `K`-invariant `φ` takes at `H g` with `g = h x k` the
value `φ(H x k) = φ(H x)`.

Part 1. The cosets `y K` (`y ∈ G`) are open and cover `Q`, so finitely many of them, say for
`y ∈ t`, cover `Q` (`IsCompact.elim_nhds_subcover`). By induction on `t` one builds a finite
`S ⊆ R` with pairwise disjoint images such that, for every `y ∈ t` for which some `g ∈ Q` with
`P g` lies in `y K`, the image of `y K` equals the image of `x K` for some `x ∈ S`. At a new `y`
with such a `g`, the hypothesis gives `x ∈ R` with `H g` in the image of `x K`; that image meets,
hence equals, the image of `y K`. If it already equals the image of some `z K` with `z ∈ S`
nothing is added; otherwise it is disjoint from all images of `z K`, `z ∈ S`, and `x` is added.
For `g ∈ Q` with `P g`, choose `y ∈ t` with `g ∈ y K`; then `H g` lies in the image of `y K`,
which is the image of `x K` for some `x ∈ S`.

Part 2. On `H \ G`, `φ` equals `∑_{x ∈ S} φ(H x) 1_{cosetImage H K x}`: at a point of some image
`cosetImage H K x₀` only the term `x₀` survives by disjointness, and it is `φ(H x₀)` by right
`K`-invariance; outside all images both sides vanish. Each image is open, hence measurable
(`isOpen_cosetImage`), and compact, hence of finite measure, so each term is integrable and the
integral of the sum is `∑_{x ∈ S} φ(H x) ν(cosetImage H K x)` (`integral_finsetSum`,
`integral_indicator_const`).

Part 3. `H ∩ x K x⁻¹` is the preimage of `K` under `h ↦ x⁻¹ h x`, so it is open in `H`, and it
contains `1`. It is compact: it is the preimage, under the closed embedding `H → G`, of the compact
set `x K x⁻¹`. So its `μH`-measure is positive and finite. By part 2 of
`QuotientCosetVolumeStatement`, `μH(H ∩ x K x⁻¹) · ν(cosetImage H K x) = μG(x K)`; dividing by
the positive factor gives the formula.

Part 4. `x K` is the preimage of `K` under `g ↦ x⁻¹ g`, whose measure is `μG(K)` by left
invariance (`measure_preimage_mul`).

Part 5. Since `ω(k) = 1` and `f(k⁻¹ y k) = f(y)` for `k ∈ K`, the weighted orbit function at
`C_δ g k` is `ω(g) ω(k) f(k⁻¹ (g⁻¹ δ g) k) = ω(g) f(g⁻¹ δ g)`, so it is right `K`-invariant. If it
does not vanish at `C_δ g`, then `f(g⁻¹ δ g) ≠ 0`, so `x⁻¹ c g ∈ K` for some `x ∈ S`, `c ∈ C_δ`,
which says that `C_δ g` lies in the image of `x K` (`mem_cosetImage_iff`). Part 2 applied to the
weighted orbit function, whose value at `C_δ x` is `ω(x) f(x⁻¹ δ x)`, gives the sum.

## Source

Waldspurger computes the orbital integrals of the functions `f^{d,e}_α` this way in the proof of
his lemma VI 4 (printed pp. 885–886). With `T_ψ` the centralizer of `i_ψ(γ)` and `I_{α^e,G}` a
parahoric subgroup, he writes `I^ε_G(f^{d,e}_α, i_{F'/F}(γ))` as the finite sum
`∑_{g ∈ Γ} mes(T_ψ \ T_ψ i_ψ(g) I_{α^e,G}) f^{d,e}_α(i_ψ(g⁻¹ γ g)) ε(det i_ψ(g))` over a system
`Γ` of representatives of double cosets, and evaluates
`mes(T_ψ \ T_ψ i_ψ(g) I_{α^e,G}) = mes(I_{α^e,G}) [K_{T'} : (g I_{α',G'} g⁻¹) ∩ T']`. Part 5 is the
first step for a general compact open `K` (in the source `K = I_{α^e,G}`, which is a subgroup and
under whose conjugation `f^{d,e}_α` is invariant) and a general finite set `S` of representatives
whose images are disjoint; part 1 produces such a set when the support is compact modulo `C_δ`
and is contained in `C_δ R K`, as for `R = i_ψ(G')` after lemma VI 3. Parts 3 and 4 give the
volume of `C_δ \ C_δ x K` as `μG(K) / μ_{C_δ}(C_δ ∩ x K x⁻¹)`; when `C_δ` has a maximal compact
subgroup `K_T` of measure `1` containing `C_δ ∩ x K x⁻¹`, the denominator is
`[K_T : C_δ ∩ x K x⁻¹]⁻¹`, which is the source's formula. The module does not construct the
representatives `Γ`, does not prove that the support of the integrand is compact modulo `C_δ`,
and does not compute the index `[K_T : C_δ ∩ x K x⁻¹]`.

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), VI 4 (proof of the lemma, the sum over `Γ` and the
volumes `mes(T_ψ \ T_ψ i_ψ(g) I_{α^e,G})`, printed pp. 885–886).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
