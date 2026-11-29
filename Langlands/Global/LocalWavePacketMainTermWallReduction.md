# The wall relation of Lapid's main-term inner products from four inputs

Module `Langlands.Global.LocalWavePacketMainTermWallReduction` states and proves
`Langlands.Global.WavePacketMainTermWallReductionStatement`:

`IntertwiningSquareIntegrableExpansionStatement → IntertwiningCocycleStatement.{0} →
IntertwiningImaginaryUnitarityStatement → StandardIntertwiningWallShiftStatement →
WavePacketMainTermWallStatement`.

The theorem `Langlands.Global.wavePacketMainTermWallReduction` proves this implication. The
module does not prove any of the four inputs. Its conclusion,
`WavePacketMainTermWallStatement` (module `Langlands.Global.LocalWavePacketMainTermWallStatement`),
is the first clause of `WavePacketMainTermFamilyStatement`: in the main term of Lapid's formula,
the inner products agree along a wall.

## The inputs

- `IntertwiningSquareIntegrableExpansionStatement`: for one square-integrable form `φ` and one
  Weyl conjugation `(w, c)`, there is a finite expansion `M(w, λ)φ = ∑_q c_q(λ) χ_q` with
  square-integrable `χ_q`. The coefficients `c_q` are meromorphic in coordinates on one domain
  that contains the whole imaginary axis, and the expansion holds on a regular region of the
  root presentation. This is the Library's finite-expansion formulation of two facts in Lapid
  (2011, §2, p.312). The first is the meromorphic continuation of `M(w, λ)` with values in a
  finite-dimensional space of square-integrable forms, which comes from his working hypothesis.
  The second is the holomorphy of `M(w, λ)` on the imaginary axis, which the paragraph right
  after the working hypothesis derives from unitarity.
- `IntertwiningCocycleStatement.{0}`: the expansions of `M(w, λ)φ`, of `M(w', μ)` applied to its
  vectors and of `M(w'w, λ)φ` combine as `M(w'w, λ) = M(w', wλ) M(w, λ)` on the common domain.
- `IntertwiningImaginaryUnitarityStatement`: on the imaginary axis, the continued
  `M(w, λ)` preserves the inner products of finite families, with coordinates transported by `w`.
- `StandardIntertwiningWallShiftStatement` (module
  `Langlands.Global.AdelicStandardIntertwiningWallShiftStatement`): if `s ∈ Ω(S, S₂)` fixes the
  hyperplane `⟨μ, α^∨⟩ = 0`, then `M(s, μ + δ)φ = M(s, μ)φ` whenever `⟨δ, α^∨⟩ = 0`.

## The proof

Lapid's argument (2011, §8, p.328), following Arthur (1982, §§1–2, pp.1298–1299), runs as
follows. Write `M(t₂, λ) = M(s, tλ) M(t, λ)` and `M(t₂', λ') = M(s, t'λ') M(t', λ')`. On the
wall, `M(s, ·)` takes the same value at `tλ` and at `t'λ'`. Unitarity of `M(s, ·)` on the
imaginary axis then transports the inner products from `S` to `S₂`. The Lean proof follows this
argument; most of the work goes into the expansions, because `WavePacketMainTermWallStatement`
gives an expansion of `∑_l b_l(λ) M(t, λ) v_l` only, not of each `M(t, λ) v_l` separately.
The lemmas live in the namespace `Langlands.Global.MainTermWall` and share one parameter list.
That list holds a root presentation `r S` of each standard parabolic `P_S`, and `hcompare`, which
says that standard regularity `⟨Re λ, α^∨⟩ > R'` for `α ∈ Δ_0 ∖ S` implies `R`-regularity for
`r S`.

1. **Generic tools.** `exists_common_threshold` finds a common regularity threshold for finitely
   many monotone conditions. `exists_shared_expansions` rewrites the expansions of finitely many
   vectors with one shared family of vectors, padding coefficients by zero. Then
   `exists_vector_expansions` applies the expansion input to every member of a finite family of
   square-integrable forms, with one shared family `χ` of vectors and one domain containing the
   imaginary axis.
   `eqOn_of_standardRegular` is the identity theorem: two functions meromorphic in coordinates
   that agree on a standard chamber agree on their common domain. It applies because the chamber
   is open (`isOpen_standardRegularRegion`) and nonempty (`exists_standardRegularParameter`).
   `sesq` expands the inner product `(·,·)_S` of finite combinations
   (`AdelicGroupPoints.inducedInnerProduct_sum_sum`, with integrability from
   `inducedInnerProductIntegrable`).
2. **`side_a`.** On the common domain, the expansion of `∑_l b_l(λ) M(t, λ) v_l` given by the
   data equals `∑_a (∑_l b_l(λ) c1_{l,a}(λ)) ψ1_a`, built from per-vector expansions
   `M(t, λ) v_l = ∑_a c1_{l,a}(λ) ψ1_a`. Both sides are meromorphic and they agree on a standard
   chamber, so the identity theorem applies.
3. **`side_b`.** Now let `t₂ = s t` on parameters. The expansion given by the data at
   `(S₂, t₂)` equals `∑_a (∑_l b_l(λ) c1_{l,a}(λ)) ∑_m c2_{a,m}(tλ) χ_m` at imaginary `λ`, where
   `M(s, μ) ψ1_a = ∑_m c2_{a,m}(μ) χ_m`. Three steps give this. Representative independence
   (`intertwiningRepresentativeIndependence`) replaces `(wt₂, ct₂)` by the composite
   `(ws · wt, cs ≫ ct)`; the parameter maps agree by the hypothesis on `t₂` and
   `weylParameter_comp_of_retraction`. The identity theorem compares the result with the
   expansion of `M(s t, λ) v_l` from `exists_vector_expansions`. The cocycle input then splits
   `M(s t, λ) v_l` at `λ`.
4. **`wall_step`.** The continuation `μ ↦ ∑_m c2_{a,m}(μ) χ_m(g)` of `M(s, μ)ψ1_a` is unchanged by
   imaginary translations `δ` with `⟨δ, α^∨⟩ = 0`, on its domain. On standard-regular `μ` this
   is the wall-shift input. Regularity depends only on `Re μ`
   (`isStandardRegularParameter_add_imaginary`), so `translate_invariant_of_open` extends the
   invariance to the whole domain.
5. **`gram_step`.** For the vectors `Φ_p` with `M(s, μ)Φ_p = ∑_m c2_{p,m}(μ) χ_m`, take an imaginary `μ₁`
   in the domain. The unitarity input says the continued vectors `∑_m c2_{p,m}(μ₁) χ_m` have the
   same Gram matrix in `(·,·)_{S₂}` (coordinates `e₂ = s ∘ e`) as the `Φ_p` in `(·,·)_S`. By
   `sesq`, the same holds for finite linear combinations.
6. **`main_identity`.** This combines the steps for one choice of `(S, S₂, t, t₂, t', t₂')`.
   Take shared expansions `ψ1` of the `M(t, λ) v_{j,l}` and `ψ1'` of the `M(t', λ') v'_{j',l}`.
   Expand `M(s, ·)` on the joint family `Φ = Fin.append ψ1 ψ1'`. Write `tλ = i y` and
   `t'λ' = i y'` (`weylParameter_imaginaryParameter`). The hypothesis
   `⟨tλ + t' conj(λ'), α^∨⟩ = 0` then says that `δ = i (y' − y)` satisfies `⟨δ, α^∨⟩ = 0`. On
   the `S` side, `sesq` and `side_a` express both inner products through `(Φ_p, Φ_{p'})_S`.
   On the `S₂` side, `side_b` expands both vectors through `M(s, ·)`: the first at `i y`, the
   second at `i y'`. `wall_step` moves the second to `i y = i y' − δ`, and `gram_step` at `i y`
   gives the same combination of `(Φ_p, Φ_{p'})_S`.
7. **`wavePacketMainTermWallReduction`.** The theorem unpacks `WavePacketMainTermWallStatement`
   and applies `main_identity`. The root presentations are those of the standard parabolic family
   `StandardParabolicFamily.ofMaximalSplitTorus` of `(i, ν)`
   (`StandardParabolicFamily.rootPresentation`), whose parabolics, Levi subgroups and split
   components are, by definition, those of `Standard.parabolicScheme`. `hcompare` comes from
   `StandardParabolicFamily.exists_isRegularParameter_of_coroot_lt`, after identifying
   `restrictToTorus` with `StandardParabolicFamily.torusRestrictReal`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
  Math. Proc. 13 (2011), §2, p.312 (working hypothesis and holomorphy on the imaginary axis) and
  §8, p.328 (the `(G, M)`-family of the main terms)
  (`lapid-2011-asymptotic-inner-product-truncated-eisenstein`).
- J. Arthur, *On a family of distributions obtained from Eisenstein series II: Explicit
  formulas*, Amer. J. Math. 104 (1982), §1, p.1293 and §2, pp.1298–1299
  (`arthur-1982-eisenstein-distributions-II`).
