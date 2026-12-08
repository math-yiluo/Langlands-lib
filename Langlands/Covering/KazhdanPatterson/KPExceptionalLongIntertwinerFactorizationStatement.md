# Factorization of the long intertwining integral near an exceptional point

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerFactorizationStatement`
states that near an exceptional point of the Kazhdan–Patterson cover of `GL_r(𝔸_K)`, the long
intertwining integral of some section of `𝓕₀(ω)` equals, in its range of absolute convergence,
the ratio of the normalizing products of completed L-functions times a function holomorphic near
`0` that does not vanish at `0`. The module states this and does not prove it.

## Setting and notation

The setting is that of `KPExceptionalLongIntertwinerNonvanishingStatement` and
`KPExceptionalResidueStatement`: restricted-product cocycle data `D` over the number field `K`,
with coefficients `A` killed by `n`; a lift `σ` of the rational points; a character `ε` of `A`; a
measure `μ` on `𝔸_K`; an exceptional quasicharacter `ω` of `kpPowerCenterPreimage D c` extending
`ε` (`IsKPEisensteinCharacter`, `IsKPAdelicExceptionalCharacter`) with real exponent `l`
(`IsKPEisensteinExponent`); its root characters `χ i j` (`IsKPRootPowerHeckeCharacter`) and their
completed L-functions `Λ i j` in Tate's normalization (`HeckeCharacter.IsCompletedLFunction`),
for `i < j`. The sections are `𝓕₀(ω) = kpEisensteinSections D c σ hOpen hπ hA hσ ω`.

Write `Pos` for the pairs `(i, j)` with `i < j`, `z_{ij}(ν) = n(νᵢ - νⱼ)` for
`ν : Fin r → ℂ`, `w₀ = Fin.revPerm` for the longest permutation and `(w₀ν)ᵢ = ν (w₀ i)`. The
parameter `ν` lies in the range of absolute convergence of the intertwining integrals when
`IsKPEisensteinDominant (fun i => l i + (ν i).re)`, that is, when `λ + Re ν - ρ` lies in the open
dominant Weyl chamber.

## Declarations

- `KPExceptionalLongIntertwinerFactorizationProperties D c hOpen hπ hA σ hσ ε μ`: for every
  exceptional `ω` with exponent `l`, root characters `χ` and completed L-functions `Λ` as above,
  there exist
  - a section `f ∈ 𝓕₀(ω)` and a flat family `F` through it (`IsFlatBorelFamily`);
  - a point `g` of the cover and the diagonal `t` of an Iwasawa factorization of its image
    (`IsBorelIwasawaDiagonal`);
  - a preconnected open set `Ω ⊆ ℂ^r` containing `0` and some `ν` with
    `IsKPEisensteinDominant (fun i => l i + (ν i).re)`;
  - a function `E` complex differentiable on `Ω` with `E 0 ≠ 0`,

  such that at every `ν ∈ Ω` with `IsKPEisensteinDominant (fun i => l i + (ν i).re)` at which
  every `Λ i j` (`i < j`) is analytic at `z_{ij}(ν)` and at `1 + z_{ij}(ν)`,

  `(∏_{(i,j) ∈ Pos} Λ i j (1 + z_{ij}(ν))) · borelIntertwiningIntegral … μ w₀ (F ν) g`
  `= borelHeightCharacter (w₀ν) t · (∏_{(i,j) ∈ Pos} Λ i j (z_{ij}(ν))) · E ν`.

  Here `borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w₀`
  is the long intertwining integral `I_{w₀}` of the cover, formed with the adelic topology
  `D.adelicTopology`.
- `KPExceptionalLongIntertwinerFactorizationStatement`: for every number field `K`, every `n` with
  a primitive `n`-th root of unity in `K`, every `r` and `c`, and the data of the Kazhdan–Patterson
  cover built from their Hilbert symbol (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, with
  the rational lift `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`), every injective
  `ε : μ_n(K) →* ℂˣ` and every additive Haar measure `μ` on `𝔸_K` with
  `IsCovolumeOneAdeleHaar μ`, the cover satisfies
  `KPExceptionalLongIntertwinerFactorizationProperties`. The binders are those of
  `KPExceptionalLongIntertwinerNonvanishingStatement`.

## Mathematical content and provenance

The statement is derived from Kazhdan and Patterson's factorization of the intertwining integrals
(*Metaplectic forms*, §II.1); it is not a single numbered statement of theirs. The sections
`𝓕₀(ω)` of the Library form Kazhdan and Patterson's first realization. The factorization holds in
their second realization `𝓕_*`, whose sections transform on the left by a character `ω_*` of a
maximal abelian subgroup `H_*` of the preimage `H` of the diagonal torus. The two are related by
an isomorphism that sums over rational diagonal translates, so the scalar `E` is formed from a
finite sum of values of a tensor, not from one value. Kazhdan and Patterson's argument, with
this transfer made explicit, runs as follows.

1. *The two realizations* (printed pp. 108–109). In Kazhdan and Patterson's notation, `H*_k` is
   the group of rational points of the torus in the cover, `H̃_{n,𝔸} Z̃_𝔸` is the adelic group of
   `n`-th powers and centre, and `H*_{n,k} Z*_k` is its group of rational points. The first
   realization `𝓕₀(ω₀)` consists of the functions with `f₀(b g) = (ω₀ μ_𝔸)(b) f₀(g)` for
   `b ∈ (H*_k H̃_{n,𝔸} Z̃_𝔸) N*_{+,𝔸}`, with `ω₀ μ_𝔸` trivial on `H*_k`. Because
   `((H*_k H̃_{n,𝔸} Z̃_𝔸) ∩ H̃_{*,𝔸}) / H̃_{n,𝔸} Z̃_𝔸` is finite, the extension `ω_*` of `ω₀` to
   `H̃_{*,𝔸}` is chosen equal to `ω₀` on `(H*_k H̃_{n,𝔸} Z̃_𝔸) ∩ H̃_{*,𝔸}`. The second
   realization `𝓕_*(ω_*)` consists of the functions with `f_*(b g) = (ω_* μ_𝔸)(b) f_*(g)` for
   `b ∈ H̃_{*,𝔸} N*_{+,𝔸}`. There are mutually inverse isomorphisms between `𝓕₀(ω₀)` and
   `𝓕_*(ω_*)`, compatible with right translations. The one from `𝓕_*` to `𝓕₀` is
   `f₀(g) = ∑_{h ∈ H*_{n,k} Z*_k \ H*_k} f_*(h g)`.
   Kazhdan and Patterson take `f_*` to be a finite sum of pure tensors `⊗_v f_{*,v}`, where
   `f_{*,v}` is the canonical `K_v`-invariant vector with value `1` at `1` at almost all places
   (p. 109). The finite linear combinations of such pure tensors form the algebraic restricted
   tensor product of the local induced spaces with respect to their normalized spherical
   reference vectors; this is the space used on p. 109 and in Proposition II.1.2. §0.2 (printed
   p. 52) uses the same restricted-product construction for smooth functions on the adelic cover,
   with a different choice of reference functions, supported in the preimages of the maximal
   compact subgroups. A general smooth section need not lie in the restricted tensor product of
   the induced spaces: with two archimedean places, a smooth function of the two archimedean
   variables need not be a finite sum of products. For such sections the components at the archimedean
   places are kept together in one smooth function, as in `KPFactorizableSectionsStatement`. The
   argument below needs only one section. It chooses a pure tensor `f_* = ⊗_v f_{*,v}` in the
   second realization whose components are the normalized spherical vectors at almost all
   places. The height character
   `‖·‖^ν` is a character of the whole torus of the cover that is trivial on `H*_k` (product
   formula). So the isomorphisms carry flat families to flat families (`(ω_ν ω)_* = ω_ν ω_*`).

   *Regrouping the sum.* Let `b ∈ H*_k ∩ H̃_{*,𝔸}`. Then `f_*(b h g) = (ω_* μ_𝔸)(b) f_*(h g)`, and
   `(ω_* μ_𝔸)(b) = (ω₀ μ_𝔸)(b) = 1`. Hence the summand depends only on the class of `h` in
   `(H*_k ∩ H̃_{*,𝔸}) \ H*_k`. Each such class consists of
   `m = [H*_k ∩ H̃_{*,𝔸} : H*_{n,k} Z*_k]` classes of the printed quotient, and `m` is finite.
   Indeed, the kernel of `H*_k ∩ H̃_{*,𝔸} → ((H*_k H̃_{n,𝔸} Z̃_𝔸) ∩ H̃_{*,𝔸}) / H̃_{n,𝔸} Z̃_𝔸`
   (a finite group) is `H*_k ∩ H̃_{n,𝔸} Z̃_𝔸`, and this equals `H*_{n,k} Z*_k`. Here `Z*_k` is
   the group of rational lifts of the adelically central scalars: the lifts of the rational
   scalars that are central at every place. This is the reading under which `H*_{n,k} Z*_k` is the
   group of rational points of `H̃_{n,𝔸} Z̃_𝔸`. To see the equality, let `diag(a₁, …, a_r)` be rational and lie in `H̃_{n,v} Z̃_v` at every place. Then
   every ratio `aᵢ / aⱼ` is an `n`-th power in every completion, hence in `K`, by Kummer theory and
   the Chebotarev density theorem (`K` contains `μ_n`). So the element lies in `a₁ · H*_{n,k}`. At
   every place the scalar `a₁` is a central scalar times an `n`-th power, hence central. By
   Proposition 0.1.1 (printed p. 42), a scalar `a` is central at `v` exactly when
   `a^{r-1+2rc} ∈ K_v^{×n}`. So `a₁` lies in `Z*_k`. The equality fails if `Z*_k` is read as
   the group of all rational scalars. For `K = ℚ`, `n = r = 2` and `c = 0`, the scalar `2I` is
   rational, but `2` is not a square in `ℚ₂`. In `GL₂(ℚ₂)` the central scalars (by
   Proposition 0.1.1) and the diagonal squares both have square diagonal entries, so their
   products do too, and `2I` lies outside `H̃_{n,v} Z̃_v` for `v = 2`. Therefore
   `f₀(g) = m · ∑_{h ∈ (H*_k ∩ H̃_{*,𝔸}) \ H*_k} f_*(h g)`. Here `m` is the index for the
   chosen maximal abelian subgroup `H̃_{*,𝔸}`. A different choice of the local subgroups at
   finitely many places can change it. It does not depend on the section, the evaluation point
   `g` or the flat parameter.
   (Step 7 of the page of `KPExceptionalConstantTermHolomorphyStatement` gives a bound of the
   same kind for the classes contributing to the constant term.)

   *The target.* Proposition II.1.2 maps `𝓕_*(ω_*)` to the second realization of `w₀ω`. This is
   formed with the conjugate subgroup `w₀ H̃_{*,𝔸} w₀⁻¹` and the character `w₀ω_*`. The groups
   `H*_k` and `H̃_{n,𝔸} Z̃_𝔸` are Weyl stable. At the places where `H̃_{*,v}` is the canonical
   subgroup of printed p. 59, `H̃_{*,v}` is normalized by the Weyl group, so the conjugate agrees
   with `H̃_{*,v}` there; it may differ at the remaining finitely many places. The transport and
   the regrouping apply on the target with `H̃_{*,𝔸}` replaced by `w₀ H̃_{*,𝔸} w₀⁻¹`. The
   corresponding finite index is written `m'`.
2. *Factorization* (Proposition II.1.2, printed p. 110). In the range of absolute convergence the
   intertwining integral `I_{w₀}` of `𝓕₀` corresponds under these isomorphisms to the
   intertwining integral `I*_{w₀}` of `𝓕_*`. For a pure tensor, `I*_{w₀}` is the tensor product of
   the local intertwining integrals `I_{w₀,v}`, formed with self-dual measures on the unipotent
   radicals. An additive Haar measure `μ` on `𝔸_K` with `meas(𝔸_K / K) = 1` is the self-dual
   measure.
3. *Unramified places* (Proposition I.2.4, printed p. 63). At the places where `ω_v` is
   unramified and normalized and `f_{*,v}` is the canonical spherical vector, the local integral
   multiplies the spherical vector by `∏_{α>0} L_v(ω_α) L_v(|·| ω_α)⁻¹` (up to a measure
   constant that is `1` at almost all places). Kazhdan and Patterson then renormalize
   (printed p. 110, last display):
   `I*_{w₀}(f_*) = {∏_{α>0} L(ω_α) L(‖·‖ ω_α)⁻¹} ⊗_v N_v f_{*,v}`, with
   `N_v = ∏_{α>0} L_v(|·| ω_α) L_v(ω_α)⁻¹ · I_{w₀,v}`. Outside a finite set `S` of places,
   `N_v f_{*,v}` is the canonical spherical vector of the target.
4. *The scalar `E`.* For `α = (i, j)` the L-function `L(ω'_α)` at the parameter `ν` is `π^{r₂}`
   times `Λ i j (z_{ij}(ν))`, `r₂` the number of complex places (`IsKPExceptionalResidue`). At an
   exceptional point `n(lᵢ - lⱼ) = j - i` for `i < j`
   (`IsKPAdelicExceptionalCharacter.natCast_mul_sub_eq`), so the root character `α = (i, j)` at
   `ν` has exponent `(j - i) + Re z_α`. Take for `f₀` and `F ν` the transports of a pure tensor
   `f_*(ν) = ⊗_v f_{*,v}(ν)` along a flat family. Write `Φ(ν)` for the transport of
   `⊗_v N_v f_{*,v}(ν)` to the first realization of the target, by the printed formula of step 1
   on the target. The powers of `π` cancel in the quotient of printed p. 110. Each positive root
   contributes one factor `π^{r₂}` to `L(ω_α)` in the numerator and one to `L(‖·‖ ω_α)` in the
   denominator, so `∏_{α>0} L(ω_α) L(‖·‖ ω_α)⁻¹ = ∏_{α>0} Λ_α(z_α) Λ_α(1 + z_α)⁻¹`. The printed
   transport commutes with the intertwining integrals, because `H*_k` and `H*_{n,k} Z*_k` are
   Weyl stable. The measure `μ` has covolume one, so it is the self-dual measure of step 2. By
   steps 1–3, at the points of the range of absolute convergence,
   `(∏_{α>0} Λ_α(1 + z_α)) · I_{w₀}(F ν)(g) = (∏_{α>0} Λ_α(z_α)) · Φ(ν)(g)`.
   The statement's identity therefore holds with
   `E(ν) = Φ(ν)(g) / borelHeightCharacter (w₀ν) t`. The height factor is an exponential in `ν`
   and never vanishes.
5. *The rational torus sum is finite.* Fix `g` and a finite set `S_g ⊇ S` of places such that,
   for `v ∉ S_g`, `g_v ∈ K_v`, `|n|_v = 1`, `ω_v` is unramified and normalized, and `H̃_{*,v}` is
   canonical, hence equal to its `w₀`-conjugate. By the support calculation of Lemma I.1.3
   (printed pp. 59–60), at such `v` the canonical spherical vector, for every `ν`, is supported
   on `N_v H̃_{*,v} K_v`. So the value `(N_v f_{*,v}(ν))(h g_v)` vanishes unless `h ∈ H̃_{*,v}`.
   The subgroup `H̃_{*,v}` contains `H̃_{n,v} Z̃_v`, of finite index, so the quotients
   `H̃_{*,v} \ H̃_v` (and those for the conjugate subgroup at `v ∈ S_g`) are finite. Suppose two
   classes `h, h'` lie in `H̃_{*,v}` for all `v ∉ S_g` and have the same images in the local
   quotients at `v ∈ S_g`. Then `h⁻¹ h'` lies in `H*_k ∩ w₀ H̃_{*,𝔸} w₀⁻¹`. Hence, in the regrouped
   sum of step 1, only the classes in a finite set `F_g`, independent of `ν`, contribute:
   `Φ(ν)(g) = m' · ∑_{h ∈ F_g} ∏_v (N_v f_{*,v}(ν))(h g_v)`. In particular the printed sum
   defining `Φ(ν)(g)` has only finitely many nonzero terms.
6. *Holomorphy of `E`.* Take for `Ω` the convex open set of the `ν` with
   `(j - i) + n Re(νᵢ - νⱼ) > 0` for all `i < j`. It contains `0` and every `ν` with large
   positive gaps `Re(νᵢ - νᵢ₊₁)`, in particular points of the dominant range. In each summand of
   step 5, the factor at a place `v ∉ S_g` is a value of a character of `H_{*,v}` at `h`. Such a
   factor is an exponential in `ν`, and equals `1` at almost all `v`. At `v ∈ S_g \ S` the factor
   is a value of the spherical vector of parameter `w₀ν`. Through the Iwasawa decomposition of
   `h g_v` it is again an exponential in `ν`. At `v ∈ S` the local integrals converge absolutely
   and are holomorphic in `ν` on `Ω` (Proposition I.2.3, printed pp. 62–63, and its archimedean
   analogue, Proposition I.6.1 and Theorem I.6.4, printed pp. 102–104). On `Ω` the local factors
   `L_v(1 + z_α)` have no poles, and the `L_v(z_α)⁻¹` are entire. So `Φ(ν)(g)`, and with it `E`,
   is holomorphic on `Ω`.
7. *Nonvanishing at `0`.* At `ν = 0` the local factors `L_v(0)` and `L_v(1)` of the root
   characters are finite and nonzero. Their characters have exponents `j - i` and `j - i + 1`
   respectively, both at least `1`.
   Choose at each `v ∈ S` a local section `f_{*,v}` whose image under the convergent local
   intertwining integral is nonzero. Then the tensor `⊗_v N_v f_{*,v}(0)` is a nonzero element of
   the second realization, and its transport `Φ(0)` is nonzero because the isomorphisms of step 1
   are injective. Choosing `g` with `Φ(0)(g) ≠ 0`, and `S_g` as in step 5 for that `g`, gives
   `E(0) = Φ(0)(g) ≠ 0`, since the height factor equals `1` at `ν = 0`.

The form of the identity, with both normalizing products as factors, is the one used by
`exists_tendsto_inv_prod_mul_of_eq_mul` in
`Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwiningLimit`. It is stated only at
points where every `Λ i j` is analytic at `z_{ij}(ν)` and `1 + z_{ij}(ν)`, so both products are
honest values of the completed L-functions.

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerNonvanishingReduction`
proves that this statement implies `KPExceptionalLongIntertwinerNonvanishingStatement`.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
  page − 33. Proposition 0.1.1 (central scalars), printed p. 42 (PDF p. 9); §0.2 (smooth functions as finite
  linear combinations of pure tensors), printed p. 52 (PDF p. 19); Lemma I.1.3 and the
  canonical subgroup and spherical vector, printed pp. 59–60 (PDF pp. 26–27); Proposition I.2.3
  and Proposition I.2.4, printed pp. 62–63 (PDF pp. 29–30); Proposition I.6.1 and Theorem I.6.4,
  printed pp. 102–104 (PDF pp. 69–71); the first and second realizations, the choice of `ω_*` and
  the inverse isomorphisms between them, printed pp. 108–109 (PDF pp. 75–76), with the inverse
  `f₀(g) = ∑_{h ∈ H*_{n,k} Z*_k \ H*_k} f_*(h g)` on p. 109; Proposition II.1.2 and the
  renormalized operator `I_w`, printed p. 110 (PDF p. 77); the normalized long intertwining
  operator `Ĩ_{w₀}` at an exceptional point, printed p. 114 (PDF p. 81).
