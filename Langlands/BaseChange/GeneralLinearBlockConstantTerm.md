# The constant term estimate for block parabolics of `GL_n`

Lean module: `Langlands.BaseChange.GeneralLinearBlockConstantTerm`. The proposition
`GeneralLinearBlockConstantTermStatement`, its proof `generalLinearBlockConstantTerm` and the
theorem `GeneralLinear.exists_blockConstantTerm_le` are in the namespace `Langlands.BaseChange`;
the auxiliary declarations are in `Langlands.BaseChange.BlockConstantTerm`.

## Main result

Let `F` be a nonarchimedean local field (`IsNonarchimedeanLocalField F`), `n > 0`, and `B` a block
shape of `n` (`GeneralLinear.BlockShape n`: an ordered decomposition `n = n_1 + ... + n_r`, with
`B.size i = n_i`). Write `U_B ⊆ GL_n(F)` for the block upper unipotent radical
(`B.unipotentSubgroup F`), `m = (m_i) ↦ diag(m_1, ..., m_r)` for the block diagonal embedding
(`B.leviEmbedding F`) of `B.Levi F = ∏ GL_{n_i}(F)`, and

`δ_B(m) = ∏_{i<j} |det m_i|^{n_j} |det m_j|^{-n_i}`

for the block modulus `(LocalFieldData.ofInstances F).leviModulus B`. Let `σ = matrixHeight F n`
be the logarithmic matrix height, `σ(g) = log max(‖g‖, ‖g⁻¹‖)`, where `‖·‖` is the largest
residue-normalized absolute value of the entries. For every `a`, let `Ξ_a` be Waldspurger's spherical
function of `GL_a(F)` for the upper triangular Borel subgroup and the standard integral compact
subgroup `K_a = GL_a(𝒪_F)`, read on matrices:

`Ξ_a(g) = rationalXi (hK a) (hI a) (e_a⁻¹ g)`,

where `e_a = GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv a F` identifies the
rational points of the group scheme `GL_a` with `GL_a(F)`, `K_a` is
`(GroupScheme.GeneralLinear.standardIntegralModel 𝒪[F] F (Fin a)).integralPoints`, the Borel
subgroup is `standardParabolicPoints` of the diagonal torus for the cocharacter
`GL.upperCocharacter F a`, and `hK a`, `hI a` are the compactness of `K_a` and the factorization
`GL_a(F) = P_a K_a`, taken as hypotheses.

`GeneralLinearBlockConstantTermStatement` is the proposition: for every such `F`, `n > 0`, `B`,
`hK`, `hI`, every Haar measure `μU` on `U_B` (for any Borel measurable structure on `GL_n(F)`) and
every real `d` there are reals `d'` and `c ≥ 0` such that for every `m ∈ B.Levi F`, with
`ḿ = diag(m_1, ..., m_r)`,

```
δ_B(m)^{1/2} ∫⁻_{U_B} Ξ_n(ḿ u) (1 + σ(ḿ u))^(-d') dμU(u)
  ≤ c · ∏_i Ξ_{n_i}(m_i) · (1 + σ(ḿ))^(-d).
```

The left side is a lower Lebesgue integral of `ENNReal.ofReal` of the integrand; the right side is
`ENNReal.ofReal` of the displayed real number. The exponents `d` and `d'` are real numbers and
`d'` is not asserted to be nonnegative. The hypotheses `hK a` and `hI a` are assumed for every `a`
and serve to name `Ξ_a`; the proposition makes no assertion when they fail.

`generalLinearBlockConstantTerm` proves the proposition. For a fixed field it is the theorem
`GeneralLinear.exists_blockConstantTerm_le`, with `F` implicit and the same hypotheses
`(hn : 0 < n) (B) (hK) (hI) (μU) (d)`.

The proposition is stated with the local instance `locallyOfFiniteType_generalLinear` (the group
scheme `GL_N` over a field is locally of finite type, from its smoothness) and the local
instances `rationalWeightsTopology` etc. of
`Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeights` for the topology and the Borel
structure on the rational points.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), 235–333, DOI 10.1017/S1474748003000082 (literature id
`waldspurger-2003-plancherel`). Page numbers are the printed ones; the PDF page is the printed
page minus 234. The quotations were checked against the text of PDF pages 18 and 28.

- Proposition II.4.5, printed p. 262, for a standard parabolic `P = MU`: "Soit `d ∈ ℕ`. Il
  existe `d' ∈ ℕ` et `c > 0` tels que pour tout `m ∈ M`, on ait l'inégalité
  `δ_P(m)^{−1/2} ∫_Ū Ξ(mū)(1 + σ(mū))^{−d'} dū ⩽ cΞ^M(m)(1 + σ(m))^{−d}`."
  The remark after the proof (printed p. 263) extends it to semi-standard parabolic subgroups.
  The Library states this on actual rational points as `RationalConstantTermEstimateStatement`
  (module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalConstantTerm`), for the
  radical `U_J` and the modulus `δ_{U_J}` of `P_J` on `U_J`, and proves it as
  `rationalConstantTermEstimate`.
- II.1, printed p. 252: `Ξ^M` is defined on `M` "comme on vient de définir `Ξ` sur `G`".

The main theorem is Proposition II.4.5 for `G = GL_n`, `P_J` the block upper triangular
parabolic of `B`, transcribed to matrices. As in `RationalConstantTermEstimateStatement`, it is
the source's inequality for the semi-standard parabolic `P̄_J = M_J Ū_J` opposite to `P_J`: the
radical of the opposite of `P̄_J` is `U_J`, and the modulus of `P̄_J` is the inverse of the
modulus of `P_J`, so that the source's `δ_P(m)^{−1/2} ∫_Ū` becomes `δ_B(m)^{1/2} ∫_{U_B}`. The
exponents are real here and natural numbers in the source, and the constant is `c ≥ 0` here and
`c > 0` in the source; the Lean statement is the weaker form in both respects. Two facts used in the transcription are not stated in
the source in this form and are proved here: the moduli `δ₀` and `δ_{U_J}` are the block moduli
of the corresponding block shapes, and `Ξ^{M}` of the block diagonal Levi subgroup is the product
`∏ Ξ_{n_i}` of the spherical functions of the blocks.

## Proof

The theorem `GeneralLinear.exists_blockConstantTerm_le` applies
`rationalConstantTermEstimate.constantTermEstimate` to the group scheme
`GL_n`, the diagonal torus, the cocharacter `GL.upperCocharacter F n` and the set
`GroupScheme.GeneralLinear.blockSimpleRoots F B` of simple roots inside the blocks. The premises
on the compact subgroup come from `generalLinearPacketCompact` (open compact `K_0`, simultaneous
standard basis, Cartan coverings) and `generalLinearIntegralCompact` (Levi Iwasawa
factorization); the closed matrix representation is the identity `𝟙`. The Haar measure on the
actual radical `U_J` is the image of `μU` under the inverse of the transport of `e_n` to the
radicals. Then the three parts of the estimate are rewritten in matrix coordinates:

- the height of the identity representation is the matrix height
  (`rationalHeight_id_eq_matrixHeight`);
- `δ_{U_J}` is the block modulus `δ_B` (`standardUnipotentModulus_eq_leviModulus`);
- `Ξ^{M}` is `∏ Ξ_{n_i}` (`rationalLeviXi_eq_prod`).

### Combinatorics and moduli (sections `Combinatorics`, `Moduli`)

- `blockShape_index_strictMono`, `blockShape_index_lt_index_iff`, `blockShape_prod_eq`: the
  standard coordinates are numbered block by block, increasingly.
- `prod_lt_div_eq_mul`: for `u : Fin n → G` in a commutative group,
  `∏_{a<b} u_a/u_b` splits as the product over pairs of blocks `i < j` of
  `(∏_{c ∈ i} u_c)^{n_j} / (∏_{d ∈ j} u_d)^{n_i}` times the products over pairs `c < d` inside each
  block.
- `leviModulus_singletons`, `determinantNorm_eq_prod_singletons`: for the singleton block shape,
  the block modulus of the diagonal part of an upper triangular `g` is `∏_{a<b} |g_aa|/|g_bb|`,
  and `|det g| = ∏ |g_aa|`.
- `leviModulus_singletons_eq_mul`: on a block diagonal upper triangular element with blocks `m_i`,
  the Borel modulus is `δ_B(m) · ∏_i δ_{Borel, n_i}(m_i)`. This is the factorization
  `δ₀ = δ_{U_J} · δ₀^{M_J}` in matrix coordinates, proved by `prod_lt_div_eq_mul`.

### Rational points (section `Rational`)

- `rationalHeight_id_eq_matrixHeight`: `rationalHeight 𝟙 (e_N⁻¹ g) = matrixHeight F N g`.
- `mem_integralPoints_iff_mem_integralGL`: the standard integral points are `GL_N(𝒪_F)`.
- `closedRestrictCharacter_eq_leviModulus`: for closed subgroups `U`, `P` of the rational points
  matched by `e_N` with the radical and the parabolic of a block shape `D`, the modulus of `P`
  acting on `U` is the block modulus of the Levi projection. The proof transports the modulus
  along `e_N` (`GroupTransport.closedRestrictCharacter_transport`) and uses the Library's
  comparison `Parabolic.localFieldGeneralLinearModulusCompatibility` of the Haar modulus with
  `leviModulus`.
- `isOpen_integralPoints`, `blockRootSubsetEquiv_singletons`, `blockSimpleRoots_subset`.
- `mem_minimalParabolic_iff`, `mem_minimalUnipotent_iff`, `mem_blockParabolic_iff`,
  `mem_blockLevi_iff`, `mem_blockUnipotent_iff`: the standard parabolic, Levi and unipotent
  subgroups for `∅` and for `blockSimpleRoots F B` are the upper triangular, block upper
  triangular, block diagonal and block unipotent matrix subgroups (from
  `GL.parabolic_blockRootSubsetEquiv`, `GL.levi_blockRootSubsetEquiv`,
  `GL.unipotent_blockRootSubsetEquiv`).
- `rationalMinimalModulus_eq_leviModulus`: `δ₀` is the singleton block modulus of the diagonal.
- `standardUnipotentModulus_eq_leviModulus`: `δ_{U_J}` at a Levi point with blocks `m` is
  `δ_B(m)`.
- `leviBlocks B`: the standard Levi subgroup `M_J(F)` is isomorphic, as a topological group, to
  `B.Levi F`; `leviEmbedding_leviBlocks`, `leviBlocks_eq`.
- `leviProductEquiv B`: `M_J(F) ≃ₜ* ∏_i (rational points of GL_{n_i})`, with
  `leviProductEquiv_apply`.
- `mem_singletons_parabolic_of_leviEmbedding`: if a block diagonal matrix is upper triangular,
  so are its blocks.
- `rationalLeviXi_eq_prod`: `rationalLeviXi (hK n) hM x = ∏_i rationalXi (hK n_i) (hI n_i) (x_i)`
  with `x_i` the components of `leviProductEquiv B x`. The proof transports `Ξ^{M}` along
  `leviProductEquiv B` (`xi_map`) to the spherical function of the product group with the product
  subgroups and the product character, and applies `xi_pi` (module
  `Langlands.HarmonicAnalysis.HarishChandraSchwartz.SphericalPi`). The character condition of
  `xi_map` is the identity `δ₀^{M_J} = ∏ δ₀^{(n_i)}` on `P₀(F) ∩ M_J(F)`: by
  `rationalMinimalModulus_eq_mul` (`δ₀ = δ₀^{M_J} δ_{U_J}`), `rationalMinimalModulus_eq_leviModulus`,
  `standardUnipotentModulus_eq_leviModulus` and `leviModulus_singletons_eq_mul`, after cancelling
  `δ_B(m)`. The elaboration of `xi_map` for the product group needs a raised heartbeat limit.
