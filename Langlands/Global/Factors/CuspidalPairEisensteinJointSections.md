# Joint local sections of cuspidal-pair sections

Module `Langlands.Global.Factors.CuspidalPairEisensteinJointSections`.

## Purpose

Let `F` be a number field, `T` and `T'` cuspidal operator realizations of ranks `r + 1` and
`t + 1`, and `φ` a section of the cuspidal-pair Eisenstein series (`IsSection T T' φ`) on
`GL_N(𝔸)`, `N = r + t + 2`, with block shape `blockShape r t`. Let `S` be a finite set of finite
places. Write

- `ι_S(y) = blockSemilocal r t S y` for the adelic element with the local matrices
  `y = (y_v)_{v ∈ S}` at the places of `S` and identity components elsewhere;
- `ι_∞(g) = jointInclusion N g` for the adelic element with the archimedean matrices
  `g = (g_i)_i` at all infinite places `i` and identity finite component;
- `twisted φ s` for the section `φ` multiplied by the height power at `s`.

This module writes the function `(y, g) ↦ twisted φ s (ι_S(y) ι_∞(g) h)` as a finite sum of
products of local data: Shahidi source sections at the places of `S` and `K`-finite induced
vectors at all infinite places, combined by one joint realization of the pair of cusp forms.
This is the description of `K`-finite sections in the compact picture of Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), §II.1, pp. 643–644: there global
induction is realized by functions from the maximal compact subgroup to the space of the cuspidal
Levi representation, and the normalized global intertwining operator is compared with products of
local normalizing factors. The source context of the present expansion is the opening of §III.1,
pp. 649–650: at the bottom of p. 649 Mœglin and Waldspurger choose one finite set of places
outside which the representations are unramified and the sections are spherical, and the
paragraph preceding Lemma III.1 on p. 650 expresses the action of the normalized global operator
through the product of the normalized local operators at the chosen places. In the setting here,
where `S` denotes a set of finite places only, the retained places are the finite places in `S`
together with all infinite places. Applying local operators place by place requires the sections
written through their local components at these places, which is what this module provides. The statement and its proof are derived: the paper uses this description without
writing it out.

## The statement

`JointLocalSectionsStatement e₀ e₁ D Dd S φ s h` is the following proposition. The data are:

- block representations `π i` at the infinite places for the shape `blockShape r t`, with linear
  isomorphisms `e₀ i` and `e₁ i` from the `K`-finite vectors of the two blocks `π i 0` and
  `π i 1` to the chosen archimedean source subspaces of `T` and of `dualRealization T'`
  (`placeDensityModels.subspace i`);
- spectral presentations `D` of `T` and `Dd` of `dualRealization T'`, whose local factors at a
  finite place `v` give the pair space `PairSpace D Dd v = π_v ⊗ π'_v` and the source space
  `PadicSourceSpace D Dd v s` of Shahidi's operator at `v`;
- `S`, `φ`, `s : ℂ` and a base point `h : GL_N(𝔸)`.

The proposition asserts that there are `d : ℕ`, Shahidi source sections
`f_fin : Fin d → ∀ v : S, PadicSourceSpace D Dd v s`, linear maps
`Λ : Fin d → (⨂_{v ∈ S} PairSpace D Dd v) →ₗ[ℂ] PairFinite T (dualRealization T')` and induced
vectors `f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t s)` such that, for all
local matrices `y` at the places of `S` and all archimedean matrices `g`,

```
twisted φ s (ι_S(y) ι_∞(g) h)
  = (∏_{v ∈ S} determinantTwist v s (y_v)) ·
      Σ_j jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁)
        (Λ_j(⊗_{v ∈ S} shahidiSourceEval (f_fin j v) (y_v)) ⊗ (⊗_i f_inf j i)) g.
```

Here `shahidiSourceEval` is evaluation at a local matrix in the Library's model of the source
of Shahidi's operator (F. Shahidi, *Fourier transforms of intertwining operators and Plancherel
measures for GL(n)*, Amer. J. Math. 106 (1984), 67–111, (0.1), p. 72; nonarchimedean places
only): smooth vectors of the normalized induction from the standard upper parabolic subgroup with
blocks of sizes `r + 1` and `t + 1` of the ordered pair of local factors, with the half modulus
`δ_P^{1/2}` and the twists `|det|^{s/2}` and `|det|^{-s/2}` on the two blocks (module
`Langlands.Representation.Shahidi.Induction`). The exponents printed on p. 72 differ from these
when read literally; the Markdown of that module (section "The induction-exponent display (pages
67 and 72)") explains the difference and why the equal-rank formula of Lemma 2.2, p. 84, supports
the normalized exponents. Further,
`determinantTwist v s` is the local determinant character relating Shahidi's normalization to the
global height twist (module `CuspidalPairEisensteinPadicSection`), `placeParameter r t s` is the
archimedean inducing parameter of each infinite place (module `ArchimedeanSection`), and
`jointTransport s Θ` is the transport of a joint realization `Θ` (module `JointRealization`):
on a coefficient `w ⊗ (⊗_i f_i)` and at `g` it is computed from the Iwasawa factors of the `g_i`.

The joint realization is fixed: `Θ = cuspidalJointRealization e₀ e₁` (module
`CuspidalPairEisensteinJointRealization`). It sends a joint coefficient, regrouped as a pair of
cusp forms written through the block models, to the function
`m ↦ φ₀(ι_∞(m_{·,0})) φ₁(ι_∞(m_{·,1}))` of the joint archimedean Levi element `m`. Its coefficient
space is `PairFinite T (dualRealization T') ⊗ ⨂_i LeviCoefficients (π i)`, where
`PairFinite T (dualRealization T')` is the tensor product of the finite factors of the
finite–infinite decompositions of `T` and of `dualRealization T'`.

### Why the finite coefficients lie in `PairFinite`

One might ask for the finite coefficients to be the tensors `⊗_v shahidiSourceEval (f_fin j v) (y_v)`
themselves, in `⨂_{v ∈ S} PairSpace D Dd v`, with a joint realization on
`(⨂_{v ∈ S} PairSpace D Dd v) ⊗ ⨂_i LeviCoefficients (π i)`. That form fails for two reasons.
First, the components of the cusp forms at the finite places outside `S` are lost: the value of
the section depends on them, and a tensor over the places of `S` alone does not record them.
Second, already for `S = ∅` one joint realization on the smaller space cannot carry two
independent finite components. For `S = ∅` the tensor over the places of `S` is `ℂ`, so a joint
realization on `ℂ ⊗ ⨂_i LeviCoefficients (π i)` is one fixed realization `ρ`. Its transport is
linear in the induced vector, so a sum `Σ_j T_ρ(f_j)` of its transports combines into the single
transport `T_ρ(Σ_j f_j)`. Now take a section whose archimedean behaviour is
`T_{ρ₁}(F₁) + T_{ρ₂}(F₂)`: two independent finite components `α₁`, `α₂` of the cusp forms give
two non-proportional realizations `ρ₁`, `ρ₂` of the archimedean coefficients, and they are paired
with two independent induced vectors `F₁`, `F₂`. Non-proportionality of `ρ₁` and `ρ₂` alone is no
obstruction: the transport is also linear in the realization (by the definition of `jointValue`
and `jointTransport` in the module `JointRealization`), so `T_{ρ₁}(F) + T_{ρ₂}(F) = T_{ρ₁+ρ₂}(F)`
for a single vector `F`. The obstruction is the independence of both pairs. At a parameter where
the induced module is irreducible, Schur's lemma identifies the span of the transports `T_ρ(F)`
with the tensor product of the space of realizations (the multiplicity space) and the induced
module, `T_ρ(F)` corresponding to `ρ ⊗ F`. The function above corresponds to `ρ₁ ⊗ F₁ + ρ₂ ⊗ F₂`,
a tensor of rank two, whereas the transports of one fixed realization `ρ` give `ρ ⊗ f`, of rank
at most one. The finite factor `PairFinite T (dualRealization T')` keeps the two components
apart: `α₁` and `α₂` are independent vectors of it, the one realization `Θ` restricted to
`α_k ⊗ ⨂_i LeviCoefficients (π i)` is `ρ_k`, and the function is
`T_Θ(α₁ ⊗ F₁) + T_Θ(α₂ ⊗ F₂)`. This argument is given here in prose. The statement therefore keeps the finite parts of both cusp forms as the
coefficient space `PairFinite T (dualRealization T')`, and the local source values at `S` enter
through the linear maps `Λ_j`.

## The theorem

`jointLocalSections D Dd S hφ hspan he₀ he₁ s hhS hhinf : JointLocalSectionsStatement e₀ e₁ D Dd S φ s h`
(with `[CompactSpace (AdeleQuotient F)]`) under the hypotheses

- `hφ : IsSection T T' φ`;
- `hspan : HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ`: the twisted
  Levi slices of `φ` lie in the finite slice spaces of the two presentations
  (module `CuspidalPairEisensteinPadicLocalSlice`);
- `he₀ : ∀ i, IsBlockModel T.placeDensityModels i (π i 0) (e₀ i)` and
  `he₁ : ∀ i, IsBlockModel (dualRealization T').placeDensityModels i (π i 1) (e₁ i)`: each `e` intertwines
  the compact actions and the complexified Lie actions; these make
  `cuspidalJointRealization e₀ e₁` a joint realization (`isJointRealization_cuspidalJoint`);
- `hhS : ∀ v ∈ S, comp F N v h = 1` and `hhinf : AdelicGL.infinite F N h = 1`: the base point is
  the identity at the places of `S` and at all infinite places.

*Proof.*

1. **Factor the base point.** `exists_parabolic_compact_away_finset` writes `h = p₀ k₀` with `p₀`
   parabolic and `k₀` in the standard maximal compact subgroup, trivial at the places of `S`.
   `exists_parabolic_factor_finite` refines this to `h = q k'` with `q` parabolic, `q` and `k'`
   trivial at the infinite places, `k'` in the standard maximal compact subgroup with the same
   finite component as `k₀`, and the Levi part of `q` equal to `leviPair 1 e` for a finite Levi element
   `e`. Then `k'` is trivial at the places of `S`, and so is `q = h k'⁻¹`.
2. **Expand under the joint unitary group.** `exists_jointUnitary_expansion hφ` gives unitary
   families `κ_a` and coefficient functions `c_a`, smooth at each place and right finite under the
   joint unitary group, with `φ(x ι_∞(κ')) = Σ_a c_a(κ') φ(x ι_∞(κ_a))`. The points
   `k_a = k' ι_∞(κ_a)` lie in the standard maximal compact subgroup and are trivial at the
   places of `S`.
3. **Semilocal sections at `k_a`.** For each `a`, the semilocal-section theorem of the module
   `CuspidalPairEisensteinPadicSemilocalSection` (a private theorem there, used here through
   `open private`) writes the slice of `φ` at `ι_S(y) k_a`, separated by `separationEquiv`, as
   `Σ_l (⊗_{v ∈ S} shahidiSourceEval (f_{a,l} v) (y_v)) ⊗ q_{a,l}` with tensors `q_{a,l}` of the
   local factors outside `S`. With the twist `semilocalTwist S s y = ∏_{v ∈ S} determinantTwist v s (y_v)`,
   the slice `semilocalSlice` at `k_a` is `semilocalTwist S s y` times a linear map `Z_a`
   (built from `separationEquiv` and the `q_{a,l}`) applied to the family `U(y)` of local source
   tensors `⊗_v shahidiSourceEval (f_{a,l} v) (y_v)`.
4. **Archimedean support.** `exists_compactSlice_support` gives finite-dimensional subspaces
   `V_i` of the Levi coefficients, stable under the compact Levi subgroups, that contain the
   archimedean components of the joint coefficients of the represented slices;
   `pairDecomposition_translate_mem` shows that the joint coefficient of the finite translate by
   `e` of the slice at `ι_S(y) k' ι_∞(κ_a)` has its archimedean components in the `V_i`.
5. **The core identity.** `twisted_semilocal_jointInclusion` computes, for `p` parabolic and `k`
   unitary at every infinite place, with `σ_a(y)` the slice `semilocalSlice` at `k_a` and
   `Γ = pairDecomposition ∘ sliceTensorLift ∘ (c_e · sliceTranslate e)`,
   `twisted φ s (ι_S(y) ι_∞(p k) q k') = ∏_i χ_{s,i}(m_{p_i}) · Σ_a c_a(k) · Θ(Γ(σ_a(y)))(m_p)`.
   Since `σ_a(y) = semilocalTwist S s y · Z_a(U(y))` (step 3), with `L_a = Γ ∘ Z_a` this reads
   `twisted φ s (ι_S(y) ι_∞(p k) q k') = semilocalTwist S s y · ∏_i χ_{s,i}(m_{p_i}) · Σ_a c_a(k) · Θ(L_a(U(y)))(m_p)`,
   and for the normalized function `G y g = (semilocalTwist S s y)⁻¹ twisted φ s (ι_S(y) ι_∞(g) h)`,
   using `h = q k'`,
   `G y (p k) = ∏_i χ_{s,i}(m_{p_i}) · Σ_a c_a(k) · Θ(L_a(U(y)))(m_p)`
   (`inv_mul_mul_sum_mul` cancels the factor). The core identity is proved by `semilocal_jointInclusion_arrange` (moving `ι_∞(p)` to the left and `ι_∞(κ)` to the
   right), `twisted_jointUnitary_expansion` (the unitary expansion for the height-twisted section),
   the represented slice at `ι_S(y) k' ι_∞(κ_a)` (`semilocalSlice_spec`) carried to
   `q ι_S(y) k' ι_∞(κ_a)` by the finite Levi translate by `e` (`representsSlice_parabolic`),
   `twisted_jointInclusion_parabolic` (the section at `ι_∞(p) x` through the represented slice at
   `x`) and `finiteSliceEvaluation_jointLeviInclusion` (the slice value at a joint Levi point as
   the joint realization of the joint coefficient).
6. **Joint transports.** `exists_jointTransport_expansion_of_family`, applied to `G`, the maps
   `L_a`, the family `U` and the compact factors `placeCompactFactor N`, writes `G y` as
   `Σ_j jointTransport (Λ¹_j(U(y)) ⊗ (⊗_i f_j i))`. `exists_jointTransport_entries` replaces the
   linear maps of the whole family `U(y)` by linear maps `Λ_j` of single entries of the family,
   which are the tensors `⊗_v shahidiSourceEval (f_fin j v) (y_v)`. Multiplying back by
   `semilocalTwist S s y` gives the statement.

**What the data depend on.** All choices in the proof are made for fixed `s` and `h` (and fixed
`φ`, `D`, `Dd`, `S`, `e₀`, `e₁`), before `y` and `g` are introduced: the factorization `h = q k'`
and `e`, the unitary expansion `κ_a`, `c_a`, the semilocal sections `f_{a,l}` and tail tensors
`q_{a,l}`, the subspaces `V_i`, the maps `Z_a` and `L_a`, and hence `d`, `f_fin`, `Λ_j` and
`f_inf`. The identity then holds for all `y` and `g`. The data come from the following sources.
Each entry index `j` determines a pair `b_j = (a_j, l_j)`; the source sections are
`f_fin j = f_{a_j, l_j}`, the sections given by the semilocal expansion at the base point
`k_{a_j}`. The map `Λ_j : ⨂_{v ∈ S} PairSpace D Dd v → PairFinite T (dualRealization T')` is a map
`Λ¹_{j'}` of the expansion composed with the inclusion of the entry `b_j` (`Pi.single`). In the
proof of `exists_jointTransport_expansion` (module `JointCompactExpansion`) the maps `Λ¹_{j'}`
are coefficients of the compact expansions of the `c_a` times the coordinates of `L_a(u)` in
`W ⊗ ⨂_i V_i` with respect to bases of the `V_i`, extended linearly from the span of the `U(y)`.
On the entry `b = (a, l)` the map `L_a = Γ ∘ Z_a` attaches the tail tensor `q_{a,l}` outside `S`,
applies `separationEquiv`, the finite Levi translation by `e` with the factor `c_e`,
`sliceTensorLift` and `pairDecomposition`. The induced vectors `f_inf j` are, after the
reindexing of `exists_jointTransport_entries`, the vectors that `exists_inducedKFinite_compactAverage`
builds from the one-place factors of these expansions and the basis vectors of the `V_i`.

## Auxiliary results

In the namespace `Langlands.NormalizedIntertwining.Archimedean`, for a finite family of fields
`𝕜 i` (each `ℝ` or `ℂ` through `RCLike`), a block shape `B`, block representations `π i` and a
joint realization `Θ` on `W ⊗ ⨂_i LeviCoefficients (π i)`:

- `exists_jointTransport_expansion_of_family hΘ κ s V hV c hc_smooth hc_fin L U hL G hG`: let
  `G y` be functions on `∏_i GL_N(𝕜 i)` indexed by `y ∈ Y` with
  `G y (p k) = ∏_i χ_{s_i}(m_{p_i}) · Σ_a c_a(k) Θ(L_a(U y))(m_p)` for all parabolic `p` and unitary
  `k`, where the `c_a` are smooth at each place and right finite under the joint unitary group,
  the `L_a : X →ₗ W ⊗ ⨂_i LeviCoefficients (π i)` are linear and every `L_a(U y)` lies in
  `W ⊗ ⨂_i V_i` for finite-dimensional compact-stable `V_i`. Then there are `d`, linear maps
  `Λ_j : X →ₗ W` and induced vectors `f_j` with `G y g = Σ_j jointTransport s Θ (Λ_j(U y) ⊗ (⊗_i f_j i)) g`.
  *Proof.* On the span `Z` of the `U y`, each `L_a` lifts to `W ⊗ ⨂_i V_i`
  (`Module.projective_lifting_property` over the vector space `Z`). The function
  `Φ(u, g)`, defined by the right-hand side of the hypothesis at the Iwasawa factors
  `iwasawaParabolic` and `iwasawaCompact` of the `g_i`, agrees with `G y` at `u = U y`.
  `exists_jointTransport_expansion` (module `JointCompactExpansion`) expands `Φ` on the set of
  the `U y` with linear maps on `Z`, and `LinearMap.exists_extend` extends them to `X`.
- `exists_jointTransport_entries s Θ Λ f`: a sum `Σ_j jointTransport s Θ (Λ_j u ⊗ (⊗_i f_j i))`,
  with `Λ_j` linear in a family `u : β → M` over a finite type `β`, equals a sum
  `Σ_j jointTransport s Θ (Λ'_j (u (b_j)) ⊗ (⊗_i f'_j i))` with `Λ'_j : M →ₗ W` linear in single
  entries; `b`, `Λ'` and `f'` do not depend on `u`. *Proof.* Write `u = Σ_b Pi.single b (u b)`
  (`Finset.univ_sum_single`), expand by linearity and reindex `Fin d × β` by
  `Fintype.equivFin`.

In the namespace `Langlands.Global.CuspidalPairEisenstein`:

- `parabolic_val_eq_unipotent_mul_levi B p`: a parabolic element is its unipotent part times the
  embedding of its Levi projection.
- `placeCompactFactor N i`: the smooth compact Iwasawa factor at the infinite place `i`
  (the signed orthogonal part at a real place, the unitary part at a complex place).
- `semilocal_jointInclusion_arrange S y p κ hq hk' hqS`: if `q` and `k'` are trivial at the
  infinite places and `q` is trivial at the places of `S`, then
  `ι_S(y) ι_∞(p κ) (q k') = ι_∞(p) (q (ι_S(y) k' ι_∞(κ)))`. Elements supported at the infinite
  places commute with elements trivial there, and `q` commutes with `ι_S(y)`.
- `twisted_jointUnitary_expansion hκ hexp s hκ' x`: the unitary expansion of `φ` holds for
  `twisted φ s`, since the height power is invariant under `ι_∞(κ)` for unitary `κ`.
- `twisted_jointInclusion_parabolic hφ hz p`: if `z` represents the slice of `φ` at `x`, then
  `twisted φ s (ι_∞(p) x) = ∏_i χ_{s,i}(m_{p_i}) · finiteSliceEvaluation z (jointLeviInclusion m_p)`
  for parabolic `p` at all infinite places, where `m_p = (m_{p_i})_i` is the family of Levi
  projections and `jointLeviInclusion` places it in the adelic Levi subgroup. *Proof.* Split
  `ι_∞(p)` into a unipotent element, which the section ignores (`twisted_unipotent_mul`), and the
  Levi embedding of `jointLeviInclusion m_p`; then use
  the represented slice and `levFactor_jointLeviInclusion`.
- `pairDecomposition_sliceTranslate A₀ A₁ c e z`: the joint coefficient of
  `c · sliceTranslate e z` is `c` times the joint coefficient of the finite Levi translate of
  the lifted tensor (`sliceTensorLift_sliceTranslate`).
- `twisted_semilocal_jointInclusion`: the core identity of step 5 above, for any finite slice
  spaces `A₀`, `A₁` satisfying `HasFiniteSliceSpan`.
- `inv_mul_mul_sum_mul s hτ P c X`: `τ⁻¹ (P Σ_a c_a (τ X_a)) = P Σ_a c_a X_a` for `τ ≠ 0`.
