# Factorization of the long intertwining integral near an exceptional point, second realization

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalStarFactorizationStatement` states
the factorization of the long intertwining integral of Kazhdan and Patterson near an exceptional
point, in their second realization `𝓕_*` of the sections. Let `M_ν` be the height-normalized long
intertwining integral of a flat family through a section of `𝓕₀(ω)`. Its average `Φ M_ν` into
`𝓕_*` equals, in the global convergence chamber, the ratio of the normalizing products of
completed L-functions times a function `E(x, ν)` holomorphic in `ν` near `0`. This function has
the left transformation law of `𝓕_*`, its rational torus translates have finite support, and it
does not vanish identically at `ν = 0`. The module states this and does not prove it.

## Setting and notation

The setting is that of `KPExceptionalLongIntertwinerNonvanishingStatement`,
`KPExceptionalResidueStatement` and `KPStarInverseTransferStatement`:

- restricted-product cocycle data `D` over the number field `K`, with coefficients `A` killed by
  `n`, a lift `σ` of the rational points, a character `ε` of `A` and a measure `μ` on `𝔸_K`;
- an exceptional quasicharacter `ω` of `kpPowerCenterPreimage D c` extending `ε`
  (`IsKPEisensteinCharacter`, `IsKPAdelicExceptionalCharacter`), with real exponent `l`
  (`IsKPEisensteinExponent`);
- its root characters `χ i j` (`IsKPRootPowerHeckeCharacter`) and their completed L-functions
  `Λ i j` (`HeckeCharacter.IsCompletedLFunction`), for `i < j`.

Write `Pos` for the pairs `(i, j)` with `i < j`, `z_{ij}(ν) = n(νᵢ - νⱼ)` and `w₀ = Fin.revPerm`.
The range of absolute convergence is the global convergence chamber of Kazhdan and Patterson
(printed p. 109): `IsKPEisensteinDominant (fun i => l i + (ν i).re)`, that is, `λ + Re ν - ρ`
lies in the open dominant chamber, with `ρ` the half sum of the positive roots. Equivalently,
consecutive coordinates of `λ + Re ν` differ by more than `1`. This shifted condition is not the
local cone of positive root exponents used in step 5 below; at `ν = 0` an exceptional `ω` has
consecutive differences `lᵢ - lᵢ₊₁ = 1/n`, so `0` lies outside the global chamber when `r ≥ 2`.

For a family `H` of local maximal abelian subgroups (`IsKPLocalMaximalAbelianFamily`) with
restricted product `H̃_{*,𝔸} = kpAdelicLocalProduct D H`, a character `ω'` of `H̃_{*,𝔸}` and a
measure `μ'` on `kpStarQuotient D c σ H`, write
`Φ G (x) = ∫ (ω'(h) δ_B^{1/2}(h))⁻¹ G(h x) dμ'(h)`. This is
`kpSectionAverage (kpNumberFieldAdelicProjection D) H̃_{*,𝔸} (kpRationalPowerCenterSubgroup D c σ)
hB ω' μ' G x`, and `δ_B^{1/2}` is `borelHalfModulus`. The rational diagonal classes
`q ∈ (Fin r → Kˣ) ⧸ kpRationalStarTorus D σ H` act through
`σ (diagonalMatrixUnits K (Quotient.out q))`, written `σ(q)`.

## Declarations

- `KPExceptionalStarFactorizationProperties D c hOpen hπ hA σ hσ ε μ` holds when, for every
  exceptional `ω` with exponent `l`, root characters `χ` and completed L-functions `Λ` as above,
  there exist:
  - a section `f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω` and a flat family `F` through it
    (`IsFlatBorelFamily`);
  - a character `ω₁` with `IsConjugateCharacter (σ (permGL K w₀)) ω ω₁` and
    `IsKPEisensteinCharacter D c σ ε ω₁`;
  - a family `H` with `IsKPLocalMaximalAbelianFamily D H`, inclusions
    `hc : kpPowerCenterPreimage D c ≤ H̃_{*,𝔸}` and `hT : H̃_{*,𝔸} ≤ kpAdelicTorusPreimage D`,
    and a character `ω'` with `IsKPStarCharacter D c σ H̃_{*,𝔸} hc ω₁ ω'`;
  - a probability measure `μ'` on `kpStarQuotient D c σ H` (Borel sets of the quotient topology)
    invariant under `H̃_{*,𝔸}`;
  - a preconnected open set `Ω ⊆ ℂ^r` with `0 ∈ Ω` containing some `ν` in the global
    convergence chamber;
  - a function `E : D.cocycle.Extension → (Fin r → ℂ) → ℂ`,

  such that:
  1. for every `x`, `ν ↦ E x ν` is complex differentiable on `Ω`;
  2. for every `ν ∈ Ω`, `h ∈ H̃_{*,𝔸}` and `x`, `E (h x) ν = ω'(h) δ_B^{1/2}(h) E x ν`;
  3. for every `x`, the set of classes `q` with `E (σ(q) x) ν ≠ 0` for some `ν ∈ Ω` is finite;
  4. `E x 0 ≠ 0` for some `x`;
  5. at every `ν ∈ Ω` in the global convergence chamber, the function
     `M_ν = kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w₀ (F ν) ν` lies in
     `kpEisensteinSections D c σ hOpen hπ hA hσ ω₁`. If moreover every `Λ i j` (`i < j`) is
     analytic at `z_{ij}(ν)` and at `1 + z_{ij}(ν)`, then for every `x`

     `(∏_{(i,j) ∈ Pos} Λ i j (1 + z_{ij}(ν))) · Φ M_ν (x) = (∏_{(i,j) ∈ Pos} Λ i j (z_{ij}(ν))) · E x ν`.

  Here `kpNormalizedIntertwining w₀ G ν` is `g ↦ I_{w₀} G g / ‖t‖^{w₀ν}`, with `t` an Iwasawa
  diagonal of the image of `g` and `I_{w₀}` the long intertwining integral
  `borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w₀`.
- `KPExceptionalStarFactorizationStatement` asserts `KPExceptionalStarFactorizationProperties`
  for the Kazhdan–Patterson cover built from their Hilbert symbol
  (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, with the rational lift
  `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`). It does so for every injective
  `ε : μ_n(K) →* ℂˣ` and every additive Haar measure `μ` on `𝔸_K` with `IsCovolumeOneAdeleHaar μ`.
  The binders are those of `KPExceptionalLongIntertwinerNonvanishingStatement`.

## Mathematical content and provenance

The statement is derived from Kazhdan and Patterson's factorization of the intertwining integrals
(*Metaplectic forms*, §II.1). It is not a single numbered statement of theirs. It is the part of
their argument that takes place in the second realization. The passage back to `𝓕₀` is the
regrouped inverse sum `T = kpStarTransfer` of `KPStarInverseTransferStatement`. Combined with it,
the statement gives the factorization of `I_{w₀}(F ν)` at a single point `g` of the cover. Choose
`g` with `T (E(·, 0)) g ≠ 0`, which exists because `Φ (T (E(·, 0))) = E(·, 0)` does not vanish
identically. Then the scalar at `g` is the finite sum `∑_q E(σ(q) g, ν)` over the classes of
clause 3 at `g`.

1. *Sections and flat family* (printed p. 109). Take a pure tensor `f_*(ν) = ⊗_v f_{*,v}(ν)` in
   the second realization for `ω`, along a flat family. At almost all places `f_{*,v}` is the
   canonical spherical vector. Let `f = T f_* ∈ 𝓕₀(ω)`, where
   `T f_*(g) = ∑_{h ∈ H_{*,k} \ H_k} f_*(h g)` is the regrouped sum of
   `KPStarInverseTransferStatement`. The inverse isomorphism printed on p. 109, a sum over
   `H*_{n,k} Z*_k \ H*_k`, is `N T` for a positive integer `N`, so `f` is `1/N` times the printed
   image of `f_*`. Then `Φ f = f_*`. Let `F` be the flat family through `f`.
2. *Factorization* (Proposition II.1.2, printed p. 110). In the global convergence chamber the
   intertwining integral `I_{w₀}` of `𝓕₀` corresponds to the intertwining integral `I*_{w₀}` of
   `𝓕_*`. For a pure tensor, `I*_{w₀}` is the tensor product of the local intertwining integrals.
   These are formed with self-dual measures, and `μ` with `meas(𝔸_K / K) = 1` is the self-dual
   measure. The target of `I*_{w₀}` is the second realization for `ω₁ = ʷ⁰ω` induced from the
   Weyl conjugates `σ(w₀) H̃_{*,v} σ(w₀)⁻¹` of the local subgroups and the conjugate character.
   At the places where the local subgroup is not stable under `w₀`, this conjugate family is not
   the source family. The family `H` and the character `ω'` of the statement are these
   conjugates, and `ω'` extends `ω₁` as in `IsKPStarCharacter`. Dividing by the height
   `‖t‖^{w₀ν}`, which is multiplicative on the torus, turns the average of `I_{w₀}(F ν)` for the
   character `ω' ‖·‖^{w₀ν}` into the average `Φ M_ν` for `ω'`.
3. *Normalization* (Proposition I.2.4, printed p. 63, and p. 110, last display). For a positive
   root `α = (i, j)`, Kazhdan and Patterson (p. 110) define the power root quasicharacter
   `ω_α^n` of an inducing parameter by evaluating it on the lift of the coroot at `ξ^n`. For the
   twisted parameter `ω ‖·‖^ν` of the flat family its value is
   `χ_{ij,ν} = χ i j ‖·‖^{z_{ij}(ν)}`, where `χ i j` is the root character of `ω`
   (`IsKPRootPowerHeckeCharacter`, which is `ω_α^n` in their notation). The last display of
   p. 110 then reads
   `I*_{w₀}(f_*) = {∏_{α>0} L(χ_{ij,ν}) L(‖·‖ χ_{ij,ν})⁻¹} ⊗_v N_v f_{*,v}`, with the local
   normalizer `N_v = ∏_{α>0} L_v(|·| χ_{ij,ν}) L_v(χ_{ij,ν})⁻¹ · I_{w₀,v}`. Proposition I.2.4
   evaluates `I_{w₀,v}` on the normalized spherical vector as the product over the positive
   roots of `L_v(χ_{ij,ν}) / L_v(|·| χ_{ij,ν})` times the self-dual volume of the ring of
   integers, once per root. Let `S` be a finite set of places containing the archimedean places,
   the places where `|n|_v ≠ 1`, the places where `ω`, `f_*` or the local subgroups are not
   unramified and canonical, and the places where that volume differs from `1`. Outside `S`,
   `N_v f_{*,v}` is then the canonical spherical vector. At `ν`, the constant `π^{r₂}` occurs at
   both arguments of each global factor: `L(χ_{ij,ν}) = π^{r₂} Λ i j (z_{ij}(ν))` and
   `L(‖·‖ χ_{ij,ν}) = π^{r₂} Λ i j (1 + z_{ij}(ν))`, with `r₂` the number of complex places (as in
   `KPExceptionalResidueStatement`). So `π^{r₂}` cancels in each ratio, and the global quotient
   is `∏_{(i,j) ∈ Pos} Λ i j (z_{ij}(ν)) / Λ i j (1 + z_{ij}(ν))`.
   It remains to compare the realizations. As recorded in `KPStarInverseTransferStatement`, the
   printed map `𝓕₀ → 𝓕_*` of p. 109 is `m Φ` for a scalar `m ≠ 0`, with `Φ` the probability
   average; write `m_s` on the source side (for `ω`) and `m_t` on the target side (for `ω₁`).
   Step 1 forms `f = T f_*`, so `Φ f = f_*` and the printed image of `f` is `m_s f_*`. The
   correspondence of step 2 then reads `m_t Φ (I_{w₀} f) = m_s I*_{w₀}(f_*)`, and along the flat
   families the same holds at every `ν` of the global convergence chamber. So clause 5 holds with
   `E(x, ν) = (m_s / m_t) · (⊗_v N_v f_{*,v}(ν))(x) / ‖t(x)‖^{w₀ν}`, where `t(x)` is an Iwasawa
   diagonal of the image of `x`. The statement needs only that the residual multiplier
   `m_s / m_t` is a nonzero constant; `E` is existential, so its value does not matter.
4. *Membership of `M_ν`* (Proposition II.1.2, printed p. 110). The operator of Proposition II.1.2
   maps `𝓕₀(ω)` into `𝓕₀(ʷω)`. Applied to the parameter `ω ‖·‖^ν` of the flat family, it puts
   `I_{w₀}(F ν)` in the induced space for `ʷ⁰(ω ‖·‖^ν) = ω₁ ‖·‖^{w₀ν}`. Dividing by the height
   `‖t‖^{w₀ν}`, which is multiplicative on the torus, untwists this into `𝓕₀(ω₁)`. In the Library,
   `kpNormalizedIntertwining_mem_kpEisensteinSections_of_isArchimedeanSmooth` (module
   `Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteLevel`) reduces the membership of
   `M_ν` to its smoothness in the archimedean directions, which is part of the codomain in
   Proposition II.1.2. The finite level is `kpNormalizedIntertwining_hasFiniteLevel`, from the
   right equivariance of the intertwining integral and the flat twist. The left law is
   `isBorelInducedLaw_kpNormalizedIntertwining`, and the rational torus invariance is proved
   with it in `kpNormalizedIntertwining_mem_kpEisensteinSections` (module
   `Langlands.Covering.KazhdanPatterson.KPIntertwiningInducedLaw`). Continuity follows from
   smoothness and finite level.
5. *Law and holomorphy of `E` (clauses 1 and 2).* `⊗_v N_v f_{*,v}(ν)` transforms under
   `H̃_{*,𝔸}` by `ω' ‖·‖^{w₀ν} δ_B^{1/2}`, and the height factor cancels against
   `‖t(h x)‖^{w₀ν} = ‖h‖^{w₀ν} ‖t(x)‖^{w₀ν}`. Fix `x`. At almost all places the local factor of
   `E(x, ν)` is `1`. At the other places outside `S` it is a value of a spherical vector, an
   exponential in `ν`. At the places of `S` the local integrals converge absolutely and are
   holomorphic in `ν` near `0` (Proposition I.2.3, printed pp. 62–63; Proposition I.6.1 and
   Theorem I.6.4, printed pp. 102–104, at the archimedean places). Here `Ω` is the convex open
   cone of positive local root exponents: every `χ_{ij,ν}` has exponent
   `(j - i) + n Re(νᵢ - νⱼ) > 0`. At an exceptional point `n(lᵢ - lⱼ) = j - i`
   (`IsKPAdelicExceptionalCharacter.natCast_mul_sub_eq`), so this exponent is
   `n((λ + Re ν)ᵢ - (λ + Re ν)ⱼ)`, and `Ω` is the set where the coordinates of `λ + Re ν` strictly
   decrease. This local cone is distinct from, and larger than, the global convergence chamber
   of the statement, where consecutive differences exceed `1`. It contains `0` (exponents
   `j - i`) and every point of the global chamber.
6. *Finite support (clause 3).* Fix `x` and a finite set `S_x ⊇ S` of places, containing the
   archimedean places and the places where `|n|_v ≠ 1`, and enlarged so that at every `v ∉ S_x`:
   `x_v` is integral; the target subgroup `H v` contains the lifted integral diagonal group
   `H̃_v ∩ K̃_v`; and the inducing data are unramified and normalized, that is, `ω'` is trivial on
   `H v ∩ K̃_v`. Each condition fails at only finitely many places. At such a place `H v` is the
   canonical tame subgroup `H̃_{n,v} Z̃_v (H̃_v ∩ K̃_v)` of printed p. 59, where `H̃_{n,v} Z̃_v` is
   the local preimage of the power center (`kpLocalPowerCenterPreimage`), the center of the
   covered torus, and not the smaller `H̃_{n,v}` of p. 57. Indeed the commutative `H v` lies in the
   centralizer of `H̃_v ∩ K̃_v`, which for the Kazhdan–Patterson cover lies in that commutative
   product (`kpLocalTameTorus_decomposition_of_commutes`, module
   `Langlands.Covering.KazhdanPatterson.KPTorusTameCentralizer`), and `H v` is maximal. Write
   `H_{*,v}` for its image in the diagonal torus `T_v`. At `v ∉ S_x` the local factor
   `N_v f_{*,v}(ν)` is the canonical spherical vector for these data, for every `ν`, and it is
   supported on `N_v H_{*,v} K_v` (Lemma I.1.3, printed pp. 59–60, applied to this subgroup).
   The canonical and unramified hypotheses are needed: a translate by a torus element
   outside `H_{*,v}` of the canonical vector is still right `K̃_v`-invariant but transforms by a
   commutator-twisted character, and its support is not in `N_v H_{*,v} K_v`. So
   `E(σ(q) x, ν) ≠ 0` forces `q ∈ H_{*,v}` for all `v ∉ S_x`. These `q` form a group, which
   reduction at the places of `S_x` maps to the finite group `∏_{v ∈ S_x} T_v / H_{*,v}`, with
   `T_v` the diagonal torus of `GL_r(K_v)` and `H_{*,v}` the image of `H v`. The kernel is
   `H_{*,k}`. Each factor is finite, since the maximal commutative `H v` contains the central lifts
   of the matrices with `n`-th power entries and `K_v^× / (K_v^×)^n` is finite. So finitely many
   classes modulo `H_{*,k}` remain, independently of `ν`.
7. *Nonvanishing (clause 4).* At `ν = 0` the local factors `L_v(χ_{ij,0})` and
   `L_v(|·| χ_{ij,0})`, of exponents `j - i` and `j - i + 1`, both at least `1`, are finite and
   nonzero.
   Choosing at each `v ∈ S` a local section whose image under the convergent local intertwining
   integral is nonzero makes `⊗_v N_v f_{*,v}(0)` nonzero, so `E(x₀, 0) ≠ 0` at some point `x₀`.

The identity is stated only at points where every `Λ i j` is analytic at `z_{ij}(ν)` and
`1 + z_{ij}(ν)`, so both products are honest values of the completed L-functions.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
  page − 33. The subgroups `H̃_n` and `H̃_n Z̃`, printed p. 57 (PDF p. 24); the canonical tame
  subgroup, Lemma I.1.3 and the canonical spherical vector, printed pp. 59–60 (PDF pp. 26–27);
  Proposition I.2.3 and Proposition I.2.4, printed pp. 62–63 (PDF pp. 29–30); Proposition I.6.1
  and Theorem I.6.4, printed pp. 102–104 (PDF pp. 69–71); the second realization and the inverse
  isomorphisms, printed pp. 107–109 (PDF pp. 74–76); Proposition II.1.2 and the renormalized
  operator, printed p. 110 (PDF p. 77).
