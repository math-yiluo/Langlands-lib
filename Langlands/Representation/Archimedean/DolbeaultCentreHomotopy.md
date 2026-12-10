# The centre of `U(𝔤)` on the Dolbeault complex: the proof

Lean module: `Langlands.Representation.Archimedean.DolbeaultCentreHomotopy`. It proves
`Langlands.Archimedean.dolbeaultCentreHomotopy : DolbeaultCentreHomotopyStatement` (statement
and notation in `DolbeaultCentreHomotopyStatement.md`). The homotopy is built on the Koszul
complex `KC_q = U(𝔤) ⊗ Λ^q 𝔭⁻ ⊗ E` of the module `DolbeaultKoszulComplex`, with `𝔞 = 𝔭⁻`. Its
contraction comes from right derivative data (module `EnvelopingRightDerivative`) for
`𝔤 = (𝔨 ⊕ 𝔭⁺) ⊕ 𝔭⁻`. All declarations below are in the namespace
`Langlands.Archimedean.HermitianGrading`, except `dolbeaultCentreHomotopy`.

## The decomposition `𝔤 = 𝔮 ⊕ 𝔭⁻`

`kPlus` is the Lie subalgebra `𝔮 = 𝔨 ⊕ 𝔭⁺`. It is closed under brackets because `[𝔨, 𝔭⁺] ⊆ 𝔭⁺`
and `[𝔭⁺, 𝔭⁺] = 0`. `isCompl_kPlus_minus` shows `𝔤 = 𝔮 ⊕ 𝔭⁻`: `pr₋` kills `𝔮` and fixes `𝔭⁻`,
and `X = pr₊ X + pr₀ X + pr₋ X`. `𝔭⁻` is abelian (`lie_minus_minus`). `Ad(k)` preserves `𝔮` and
`𝔭⁻` (`ad_mem_kPlus`, `ad_mem_minus`), and `ad X` preserves both for `X ∈ 𝔨`. The proof fixes
right derivative data `R` for `(𝔮, 𝔭⁻)`; they exist by `exists_rightDerivativeData` because `𝔤` is
finite-dimensional. `κ` is the resulting contraction `contr` and `∂` the differential `bdry`.

## The `𝔨`-relations

For `X ∈ 𝔨`, `kDer σ X q` is the diagonal action `diagDer` of `X` on `KC_q`, with `σ(X)` on `E`.
`relOp σ X q = lmul(ι X) − kDer σ X q` is the relation operator, with
`x ⊗ w ↦ x ι(X) ⊗ w − x ⊗ X·w` (`relOp_tmul`). `kRel σ q` is the sum of the ranges of the relation
operators. It is stable under every map that commutes with all relation operators
(`map_mem_kRel`), in particular under:
- left multiplication by `U(𝔤)` (`lmul_mem_kRel`);
- `∂` (`bdry_relOp`);
- `κ` (`contr_relOp`, since `κ` commutes with `lmul(ι X)` for `X ∈ 𝔮` and with `kDer`).

`mem_kRel_of_one_tmul` reduces membership of the values of a `U(𝔤)`-linear map to its values on
the elements `1 ⊗ w`.

## The homotopy on the Koszul complex

`z ∈ U(𝔤)` and `u ∈ U(𝔨)` are fixed. `phi σ z u q` is the `U(𝔤)`-linear map
`Φ(x ⊗ w) = x z ⊗ w − x ⊗ (1 ⊗ u_E) w` (`phi_tmul`). `eta σ R z u q : Λ^q 𝔭⁻ ⊗ E → KC_{q+1}` is
defined by recursion on `q`, and `homH σ R z u q : KC_q → KC_{q+1}` is its `U(𝔤)`-linear extension
`H_q`:

- `η_0(w) = κ((z − u) ⊗ w)`;
- `η_{q+1}(w) = κ(Φ(1 ⊗ w) − H_q(∂(1 ⊗ w)))`.

*The homotopy identity modulo relations*, for `z` central and `z − u ∈ U(𝔤) 𝔭⁻`:
- `I3_zero`: `∂H_0 − Φ` has values in `kRel 0`;
- `I3_succ`: `∂H_{q+1} + H_q ∂ − Φ` has values in `kRel (q+1)`.

The proof:
- *Degree `0`.* `∂κ((z − u) ⊗ w) = (z − u) ⊗ w` (`bdry_contr_zero`, as `z − u ∈ U(𝔤) 𝔭⁻`). It
  remains that `x u ⊗ w ≡ x ⊗ u_E w` modulo `kRel 0` for every `u ∈ U(𝔨)`
  (`tmul_sub_mem_kRel_zero`). This holds by induction on `u` (`envInduction`): for `u = X ∈ 𝔨` the
  difference is a relation, because `D_Λ` vanishes on `Λ^0` (`derLam_zero`); products and sums
  follow.
- *Degree `q + 1`* (`I3_step`). By `U(𝔤)`-linearity it suffices to take `t = 1 ⊗ w`. Put
  `r = Φ(1 ⊗ w) − H_q(∂(1 ⊗ w))`, so `H_{q+1}(1 ⊗ w) = κ r`. By `∂κ + κ∂ = 1`, the element
  `∂κ r + H_q ∂(1 ⊗ w) − Φ(1 ⊗ w)` equals `−κ(∂ r)`. Since `z` is central, `∂Φ = Φ∂`
  (`bdry_phi`), so `∂ r = −(∂H_q s − Φ s)` with `s = ∂(1 ⊗ w)`. Here `H_{q−1} ∂ s = 0` by
  `∂∂ = 0`, so the statement in degree `q` (or `I3_zero` for `q = 0`) puts `∂ r` in `kRel q`. Then
  `κ` maps it into `kRel (q+1)`.

*Equivariance, exactly.* If `z` and `u` are central, then `η` commutes with the action of every
`X ∈ 𝔨` (`eta_kDer`). If moreover `Ad(k) z = z`, `Ad(k) u = u`, and `σK(k) σ(X) = σ(Ad(k) X) σK(k)`,
then `η` commutes with the diagonal action `kMap` of every `k ∈ K`
(`Ad(k) ⊗ Λ^q Ad(k) ⊗ σK(k)`; `eta_kMap`). The proofs go by induction on `q`:
- `κ` and `∂` commute with these actions (`contr_kDer`, `bdry_kDer`, `contr_kMap`, `bdry_kMap`);
- the `U(𝔤)`-linear extension of an equivariant map is equivariant (`ext_kDer`, `ext_kMap`);
- `Φ` is equivariant (`phi_kDer`, `phi_kMap`), because `[X, z] = 0`, `σ(X)` commutes with `u_E`,
  and `σK(k)` commutes with `u_E` (`rep_lift`);
- `z − u` is killed by `[ι(X), ·]` and fixed by `Ad(k)` (`envAd_envelopingKInclusion`,
  `envelopingAd_envelopingKInclusion`).

## From the Koszul complex to cochains

For an alternating map `c : (𝔭⁻)^q → Hom(E, V)`, the module defines:
- `cHat c : Λ^q 𝔭⁻ ⊗ E → V`, the corresponding linear map, with
  `ĉ(Y₁ ∧ ⋯ ∧ Y_q ⊗ e) = c(Y)(e)`;
- `cTilde π c : KC_q → V`, with `c̃(x ⊗ w) = x · ĉ(w)`.

Properties:
- `cTilde_lmul`: `c̃` is `U(𝔤)`-linear.
- `cTilde_bdry`: `c̃ ∘ ∂ = (d̄c)~`.
- `cTilde_kRel`: if `c` satisfies the `𝔨`-condition of a cochain, `c̃` vanishes on `kRel`. The
  `𝔨`-condition says `π(X) ĉ(w) = ĉ(X·w)` (`cHat_derLam`, `lift_cHat_eq_cHat_derLam`).
  Consequently `c̃ ∘ kDer X = π(X) ∘ c̃` (`cTilde_kDer`).
- `cTilde_kMap`: if `c` satisfies the `K`-condition and `V` satisfies `hcov`, then
  `c̃ ∘ kMap k = ρ(k) ∘ c̃`, using `ρ(k) x v = Ad(k)(x) ρ(k) v` for `x ∈ U(𝔤)`
  (`lift_envelopingAd`).
- `cTilde_comp`: `(φ ∘ c)~ = φ ∘ c̃` for `𝔤`-maps `φ`.

*The homotopy* `homotopy σ R z u π q : C^{q+1} → C^q`, on all alternating maps, is defined by
`(hc)(Y)(e) = c̃(η_q(Y₁ ∧ ⋯ ∧ Y_q ⊗ e))`, that is `ĥc = c̃ ∘ η_q`; hence `(hc)~ = c̃ ∘ H_q`
(`cTilde_homotopy`). Then:

- `homotopy_natural`: `h_{V'}(φ ∘ c) = φ ∘ h_V(c)`, by `cTilde_comp`; this holds for every
  alternating map `c`.
- `homotopy_mem`: `h` maps cochains to cochains.
  - The `𝔨`-condition of `hc` reads `π(X) c̃(η w) = c̃(η(X·w))`. This follows from
    `c̃ ∘ kDer X = π(X) ∘ c̃` and `η(X·w) = kDer X (η w)`.
  - The `K`-condition follows in the same way from `cTilde_kMap` and `eta_kMap`.
- `homotopy_identity_succ`: for `c ∈ C^{q+1}` and `w = Y₀ ∧ ⋯ ∧ Y_q ⊗ e`, `d̄(hc)(Y)(e)` equals
  `c̃(H_q ∂(1 ⊗ w))` and `h(d̄c)(Y)(e)` equals `c̃(∂H_{q+1}(1 ⊗ w))`. Their sum equals `c̃(Φ(1 ⊗ w))`,
  because `c̃` kills `kRel` (`I3_succ`). And `c̃(Φ(1 ⊗ w)) = z_V(c(Y)(e)) − c(Y)(u_E e)`.
- `homotopy_identity_zero`: in degree `0`, `h(d̄c)(Y)(e) = c̃(∂H_0(1 ⊗ w)) = c̃(Φ(1 ⊗ w))`, by
  `I3_zero`.

`dolbeaultCentreHomotopy` takes `h_V = homotopy σ R z u π` for one choice of `R`. It assembles
these results from the hypotheses `IsCentreKPart z u` (`u` central and `K`-fixed,
`z − u ∈ U(𝔤) 𝔭⁻`), the centrality and `K`-invariance of `z`, the covariance of `E`, and `hcov`.
The homotopy depends on `π` but not on `ρ`. No complete reducibility is used: the homotopy is
equivariant because the contraction is.

## Relation to the literature

The statement is a cochain-level form of the Casselman–Osborne theorem for the parabolic
subalgebra `𝔨 ⊕ 𝔭⁻` (A. Knapp and D. Vogan, *Cohomological Induction and Unitary
Representations*, Princeton 1995, Theorem 4.149, printed p. 312; see
`DolbeaultCentreHomotopyStatement.md`). Knapp and Vogan prove Theorem 4.149 by dimension
shifting from the standard injective resolution (*ibid.*, printed pp. 313–316). Another possible
route compares two lifts of the same map to a projective resolution, the Koszul resolution of
the pair (*ibid.*, Theorem 2.122, printed p. 162). The proof here works instead on the complex
`U(𝔤) ⊗ Λ^• 𝔭⁻ ⊗ E`. There:
- the passage to `U(𝔤) ⊗_{U(𝔨)} (Λ^• 𝔭⁻ ⊗ E)` is replaced by working modulo the `𝔨`-relations,
  which cochains kill;
- the homotopy comes from the explicit contraction of the module `DolbeaultKoszulComplex`, whose
  equivariance gives the equivariance of the homotopy.
