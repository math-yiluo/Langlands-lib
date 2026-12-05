# Weighted orbital integrals descended to a subgroup through a compact open subgroup

`Langlands.Analysis.Local.WeightedOrbitalSubgroupDescent` proves
`weightedOrbitalSubgroupDescent : WeightedOrbitalSubgroupDescentStatement`, together with the
lemmas it collects. Namespace `Langlands.QuotientIntegration`.

## Setting

`G` and `H` are groups that are Hausdorff, locally compact, second countable topological groups
with Borel σ-algebras, and `j : H →* G` is a closed embedding (`IsClosedEmbedding j`). `μG` and
`μH` are left-invariant measures finite on compact sets, `μH` positive on nonempty open sets, and
`K` is a compact open subgroup of `G`; `K.comap j` is the subgroup `K ∩ H` of `H`. For a subgroup
`T` of a group, `LeftQuotient T` is the space `T \ G` of cosets `T g` (module
`Langlands.Group.LeftQuotient`), and for a function `Φ` invariant under left translation by `T`,
`descend T Φ hΦ` is the function it induces on `T \ G`.

A measure `ν` on `T \ G` is *compatible* with measures on `G` and `T` (`IsCompatible`, module
`Langlands.Analysis.Local.QuotientMeasure`) when it is nonzero, regular and right-invariant and the
Weil integral formula holds for continuous compactly supported functions.

From `Langlands.TraceFormula.AbstractSimpleWeightedStatement`: for `δ ∈ G`, `C_δ` is its
centralizer (`twistedCentralizer (MonoidHom.id G) δ`); for a character `ω : G → Circle` trivial on
`C_δ` and `f : G → ℂ`, `weightedOrbitFunction ω δ hω f` is the function
`C_δ x ↦ ω(x) f(x⁻¹ δ x)` on `C_δ \ G`, and `weightedOrbitalIntegral ω δ hω ν f` is its integral
against a measure `ν` on `C_δ \ G`. The Library's `κ`-orbital integral `kappaOrbitalIntegral` of
`Langlands.BaseChange.CyclicInductionTransfer` is this integral for `ω = κ ∘ det` on `GL_n(F)`.

## Statement

`WeightedOrbitalSubgroupDescentStatement` (universes of `G` and `H`) is the conjunction of:

1. **Right `K`-invariant functions** (`IsCompatible.integral_descend_eq_of_rightInvariant`). Let
   `T` be a closed subgroup of `H` and `S = j(T)`, with right-invariant measures `μS`, `μT`, finite
   on compact sets and positive on open sets, that correspond under `j`
   (`μS.map Subtype.val = μT.map (j ∘ Subtype.val)`), and quotient measures `νS` on `S \ G`, `νT`
   on `T \ H` compatible with `(μG, μS)` and `(μH, μT)`. Let `Φ : G → ℂ` be measurable, invariant
   under left translation by `S` and right translation by `K`, nonzero only on `j(H) K`, with
   integrable descent to `S \ G`. Then

   `∫_{S\G} Φ dνS = μG(K) / μH(K ∩ H) · ∫_{T\H} Φ ∘ j dνT`.

2. **Weighted orbital integrals** (`weightedOrbitalIntegral_eq_of_compactOpen`). Let `γ ∈ H` be
   such that the centralizer `C_{jγ}` of `j γ` in `G` lies in `j(H)`, with measures `μS` on
   `C_{jγ}` and `μT` on the centralizer `C_γ` of `γ` in `H` as in part 1 and compatible quotient
   measures `νS`, `νT`. Let `ω : G → Circle` be a continuous character trivial on `C_{jγ}`, on
   `C_γ` after composition with `j`, and on `K`, and let `f : G → ℂ` be measurable, invariant
   under conjugation by `K` (`f(κ⁻¹ x κ) = f(x)` for `κ ∈ K`), with `f(g⁻¹ j(γ) g) ≠ 0` only for
   `g ∈ j(H) K`. If the weighted orbit function of `f` at `j γ` is `νS`-integrable, then

   `∫_{C_{jγ}\G} ω(g) f(g⁻¹ j(γ) g) dνS = μG(K) / μH(K ∩ H) · ∫_{C_γ\H} ω(j h) f(j(h⁻¹ γ h)) dνT`,

   that is, `weightedOrbitalIntegral ω (j γ) hω νS f` equals `μG(K) / μH(K ∩ H)` times
   `weightedOrbitalIntegral (ω.comp j) γ hωH νT (f ∘ j)`.

The quotient `μG(K) / μH(K ∩ H)` is the real quotient `(μG K).toReal / (μH (K.comap j)).toReal`.
Under the hypotheses `K ∩ H` is a compact open neighbourhood of `1` in `H`, so its `μH`-measure
is finite and positive; the statement does not use this.

The module also proves `isClosed_twistedCentralizer_id` (the centralizer of an element of a
Hausdorff topological group is closed) and `twistedCentralizer_eq_map` (for injective `j`, if
`C_{jγ}` lies in `j(H)` then `C_{jγ} = j(C_γ)`).

## Proof

Part 1 applies the Library's `IsCompatible.integral_descend_eq_of_compactOpen`
(`Langlands.Analysis.Local.QuotientCompactOpenDescent`), which gives
`∫_{S\G} Φ dνS = μH(K ∩ H)⁻¹ ∫_{T\H} Ψ dνT` with `Ψ(h) = ∫_K Φ(j(h) κ) dμG(κ)`. By right
`K`-invariance the integrand of `Ψ(h)` is the constant `Φ(j h)` on `K`, so
`Ψ(h) = μG(K) Φ(j h)` (`setIntegral_congr_fun`, `setIntegral_const`); `Ψ` is invariant under left
translation by `T` because `Φ` is. The descent of `Ψ` is `μG(K)` times the descent of `Φ ∘ j`,
and the constant comes out of the integral (`integral_smul`).

The centralizer `C_δ` is the set where the continuous maps `x ↦ x⁻¹ δ x` and `x ↦ δ` agree, so it
is closed in a Hausdorff group. If `C_{jγ} ⊆ j(H)`, an element `c = j h` of `C_{jγ}` satisfies
`j(h⁻¹ γ h) = j(γ)`, hence `h ∈ C_γ` by injectivity; conversely `j(C_γ) ⊆ C_{jγ}` because `j` is a
homomorphism.

Part 2. Put `Φ(g) = ω(g) f(g⁻¹ j(γ) g)`. It is measurable (`ω` continuous, `f` measurable), and
invariant under left translation by `C_{jγ}` because `ω` is trivial there and
`(c g)⁻¹ j(γ) (c g) = g⁻¹ j(γ) g`. For `κ ∈ K`,
`Φ(g κ) = ω(g) ω(κ) f(κ⁻¹ (g⁻¹ j(γ) g) κ) = Φ(g)` since `ω(κ) = 1` and `f` is invariant under
conjugation by `K`. `Φ(g) ≠ 0` forces `f(g⁻¹ j(γ) g) ≠ 0`, hence `g ∈ j(H) K`. With
`T = C_γ` (closed) and `S = C_{jγ} = j(C_γ)`, part 1 applies. The descent of `Φ` to `C_{jγ}\G` is
by definition the weighted orbit function of `f` at `j γ`, and the descent of `Φ ∘ j` to
`C_γ\H` is the weighted orbit function of `f ∘ j` at `γ` for `ω ∘ j`, since
`Φ(j h) = ω(j h) f(j(h⁻¹ γ h))`.

## Source

Waldspurger's lemma VI 4 (printed pp. 885–886) keeps the situation of VI 1 (printed p. 883).
There `F'/F` is a finite extension with ramification index `e` and residue degree `f`,
`n' = n / ef`, `G = GL_n(F)` and `G' = GL(n', F')`. An `F`-linear isomorphism
`ψ : F'^{n'} → F^n` compatible with the lattice chains defines an embedding `i_ψ : G' → G`.
In VI 4 the group `H' = GL(m', EF')` is a further group, embedded in `G'` by `i_{EF'/F'}`, and
`ε' = ε ∘ N_{F'/F}` is a character of `F'^×`. The lemma takes `δ ∈ F'^×` that is
`F'/F`-cuspidal, `γ' ∈ I^1_{G'}`, `α ∈ P(n/e)`, `gcd(e, p) = 1`, `γ = δ γ'` and
`d = v_{F'}(δ)`; it assumes that `γ ∈ i_{EF'/F'}(H')`, so `γ` lies in the image of `H'` in `G'`,
and that `i_{F'/F}(γ)` is regular semisimple. It compares the `ε`-orbital integral on `G` of
`f^{d,e}_α` at `i_{F'/F}(γ)` with the `ε'`-orbital integral on `G'` of `f^0_{α'}` at `γ'` when
`α = f α'`.

In the proof he fixes `h ∈ G` with `v_F(det h) ∈ r ℤ`, so that `ε(det h) = 1`, and with
`ψ = h ψ_{F'/F}` compatible with the lattice chains. Then `i_{F'/F}(γ) = h⁻¹ i_ψ(γ) h`, and a
change of variables turns the orbital integral into one at `i_ψ(γ)` over `T_ψ \ G`. If
`α = f α'`, lemma VI 3 applied at `i_ψ(γ)` places the support of the integrand in
`i_ψ(G') I_{α^e,G}`. He writes the integral as a sum over representatives `g ∈ Γ` of
`T' \ G' / I_{α',G'}`, where `T'` is the centralizer of `γ` in `G'` and the regularity of
`i_{F'/F}(γ)` gives `T_ψ = i_ψ(T')`. For each `g` he computes

- `mes(T_ψ \ T_ψ i_ψ(g) I_{α^e,G}) = mes(I_{α',G'})⁻¹ mes(I_{α^e,G}) mes(T' \ T' g I_{α',G'})`,
- `f^{d,e}_α(i_ψ(g⁻¹ γ g)) = mes(I_{α^e,G})⁻¹ mes(I_{α',G'}) f^{d,1}_{α'}(g⁻¹ γ g)`,
- `ε ∘ det_G(i_ψ(g)) = ε' ∘ det_{G'}(g)`,

and "recomposes the integral" ("On recompose alors l'intégrale") as the `ε'`-orbital integral
of `f^{d,1}_{α'}` at `γ` on `G'`. Finally `δ` is central in `G'` and
`f^{d,1}_{α'}(g⁻¹ γ g) = f^0_{α'}(g⁻¹ γ' g)` for `g ∈ G'`.

Part 2 is the measure step of this proof for an arbitrary closed embedding `j`. In the source
the group `H` of the statement is `G'`, `j = i_ψ` and `K = I_{α^e,G}`; the source's volume
formula uses that the pullback `K ∩ H` of `K` is `I_{α',G'}`. The
condition `C_{jγ} = j(C_γ)` is `T_ψ = i_ψ(T')`, the support condition is lemma VI 3, and the
restricted weight `ω ∘ j` is `ε' ∘ det_{G'} = (ε ∘ N_{F'/F}) ∘ det_{G'}`. The identity is proved
without choosing representatives. Its factor `μG(K) / μH(K ∩ H)` is
`mes(I_{α^e,G}) / mes(I_{α',G'})`, and it cancels the inverse factor
`mes(I_{α^e,G})⁻¹ mes(I_{α',G'})` in the source's comparison of `f^{d,e}_α` with
`f^{d,1}_{α'}`.

The module does not construct `f^{d,e}_α` or `f^{d,1}_{α'}`. It does not identify `K ∩ H` with
`I_{α',G'}` or `ω ∘ j` with `ε' ∘ det_{G'}`. It does not prove the support condition (lemma VI 3)
or the integrability of the orbit function; these are hypotheses here. It also does not carry
out the change of variables from `i_{F'/F}` to `i_ψ` or the final passage from
`f^{d,1}_{α'}` at `γ` to `f^0_{α'}` at `γ'`.

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), VI 1 (the groups `G'` and `i_ψ`, printed p. 883) and
VI 4 (proof of the lemma: the volumes
`mes(T_ψ \ T_ψ i_ψ(g) I_{α^e,G})` and the recomposition of the orbital integral on `G'`,
printed pp. 885–886).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
