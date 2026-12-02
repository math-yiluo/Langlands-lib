# The main part and the remainder as sums of Bruhat summands at regular parameters

The module `Langlands.Global.AdelicEisensteinPartsBruhatIdentificationStatement` states one
proposition, `Langlands.Global.EisensteinPartsBruhatIdentificationStatement`. The file states it
and does not prove it.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), pp.309–331 (`lapid-2011-asymptotic-inner-product-truncated-eisenstein`;
printed page `n` is page `n + 9` of the volume PDF), §6:

- p.321: `_QΩ_P` is the set of Weyl elements that are left `Ω(M_Q)`- and right `Ω(M_P)`-reduced,
  a set of representatives of `Q \ G / P`; for `w ∈ _QΩ_P`, `P_w ⊆ P` has Levi
  `M_P ∩ w⁻¹ M_Q w` and `Q_w ⊆ Q` has Levi `M_Q ∩ w M_P w⁻¹`; `Ω(P; Q)` is the set of
  `w ∈ _QΩ_P` with `P_w = P`, that is `w M_P w⁻¹ ⊆ M_Q`. Proposition 4: for `φ ∈ 𝒜_P` and `Re λ`
  sufficiently regular, the constant term of `E_P(·, φ, λ)` along `Q` is
  `∑_{w ∈ _QΩ_P} E^Q_{Q_w}(·, M(w, λ)φ_{P_w}, wλ)`.
- p.322, (12): this constant term is `M_Q(·, φ, λ) + ℰ_Q(·, φ, λ)` with
  `M_Q(·, φ, λ) = ∑_{w ∈ Ω(P; Q)} E^Q_{Q_w}(·, M(w, λ)φ, wλ)`.

At sufficiently regular `λ` the two formulas give
`M_Q = ∑_{w ∈ Ω(P; Q)} E^Q_{Q_w}(M(w, λ)φ, wλ)` and `ℰ_Q = ∑_{w ∈ _QΩ_P ∖ Ω(P; Q)}
E^Q_{Q_w}(M(w, λ)φ_{P_w}, wλ)`, the relative Eisenstein series being their convergent sums. The
proposition states this for the finite families and the data of
`EisensteinConstantTermPartsStatement` (module
`Langlands.Global.AdelicEisensteinConstantTermPartsStatement`), in which `M_Q` is not written with
the Weyl elements `w ∈ Ω(P; Q)` but with arbitrary rational points presenting the parameter maps.

## Data

The binders are those of `EisensteinConstantTermPartsStatement` and of
`EisensteinPartsRegularExpansionStatement` (module
`Langlands.Global.AdelicEisensteinConstantTermPartsPremises`), restricted to the hypotheses used
here, with the same names. Two binders are added; both hold in that setting:

- `[Fintype (relativeWeylGroup 𝓕.i)]`, to sum over the indices of the standard Bruhat data (the
  relative Weyl group is finite);
- `hKmin`, the Iwasawa property of `K` for the minimal standard parabolic of `𝓕`, which is the
  property `hK` for the empty set of simple roots.

The data:

- `F`, `G`, the maximal split torus `i : T → G`, the generic cocharacter `ν`, and the canonical
  standard parabolic family `𝓕 = StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`;
  `idx S` is the standard index of `𝓕` with simple roots `S`;
- `K` maximal compact in `G(𝔸)` with the Iwasawa property `hK S` for every standard parabolic and
  maximal compact Levi pullbacks; reflection data `D` (giving the coroots of the regularity
  conditions), `rho`, `hsmooth`, `hcalc` with `rho` a closed embedding; Levi retractions `π S`;
- the parabolic `P = P_J`, square-integrable forms `v l` on `P`, scalars `b l λ` and a family `E`
  with `E(λ) = ∑_l b_l(λ) E_P(v_l, λ)` at every `R`-regular `λ` for some `R`
  (`IsStandardRegularParameter`: `⟨Re λ, α^∨⟩ > R` for `α ∈ Δ_0 ∖ J`);
- for every standard `P_S` a finite type `Ω S`, rational points `w S t` and Levi maps `cw S t`
  with `IsWeylConjugation` (so `w_t M_P w_t⁻¹ = M_S`), whose parameter maps
  `wpar S t = weylParameter … (cw S t) (π S)` are distinct and exhaust `weylParameterSet`;
- functions `ψ S t a` and scalars `coeff S t a λ` with
  `∑_l b_l(λ) M(w_t, λ) v_l = ∑_a coeff S t a λ · ψ S t a` at every `R`-regular `λ` for some `R`
  depending on `(S, t)` (`intertwiningOperator` is `M(w_t, λ)`);
- functions `Erel SQ S t a` such that, for `P_S ⊆ P_SQ`, there is `R` with the following property:
  whenever the parameter `μ` of `P_S`, read in the intrinsic root presentation of the parabolic
  `P_S ∩ M_SQ` of the Levi `M_SQ` (`intrinsicNestedParameterEquiv`), is `R`-regular, then for
  every `NestedLeviParabolic` presentation `np` of `P_S` inside `P_SQ` the relative series
  `∑_{γ ∈ P_S(F) \ P_SQ(F)} (ψ S t a)_μ(γ g)` is absolutely summable and `Erel SQ S t a μ` is its sum
  (`np.relativeEisensteinSeries`). This is the regular-region clause of the hypothesis on `Erel`
  in `EisensteinPartsRegularExpansionStatement`.

The definitions:

- `IsReduced SQ S t` (as in `EisensteinConstantTermPartsStatement`): `⟨Re wpar S t λ', α^∨⟩ > 0` for
  every `α ∈ SQ ∖ S` and every `0`-regular `λ'`;
- `φM SQ λ = ∑_S ∑_{t : S ⊆ SQ, IsReduced SQ S t} ∑_a coeff S t a λ · Erel SQ S t a (wpar S t λ)`,
  Lapid's `M_Q` for `Q = P_SQ`;
- `φE SQ λ = (E λ)_Q − φM SQ λ`, Lapid's `ℰ_Q`.

## Statement

For every `SQ ⊆ Δ_0` and all standard Bruhat data `bQ` for the pair `(P, Q)`, `Q = P_SQ`
(`StandardBruhatConstantTermData 𝓕 (idx J) (𝓕.finsetIndex SQ)`, module
`Langlands.Global.AdelicStandardBruhatConstantTerm`), there is `R₀` such that for every `R₀`-regular
`λ`:

1. `φM SQ λ = ∑_{x : bQ.Index, bQ.sourceIndex x = idx J} ∑_l b_l(λ) · bQ.summand hKmin x (v l) λ`;
2. `φE SQ λ = ∑_{x : bQ.Index, bQ.sourceIndex x ≠ idx J} ∑_l b_l(λ) · bQ.summand hKmin x (v l) λ`.

Here `bQ.Index` is `_QΩ_P`, the condition `bQ.sourceIndex x = idx J` says `P_x = P`, so the first
sum is over `Ω(P; Q)` and the second over `_QΩ_P ∖ Ω(P; Q)`, and `bQ.summand hKmin x φ λ` is
`E^Q_{Q_x}(M(x, λ)φ_{P_x}, xλ)`, the sum over `Q_x(F) \ Q(F)` of the intertwining integrals of the
cell.

## Why the main part is the sum over `Ω(P; Q)`

The point `w_t` need not normalize the maximal split torus or be reduced. Its parameter map and its
operator `M(w_t, λ)` are those of a unique Weyl element `ŵ_t` with `ŵ_t Δ_0^P = Δ_0^S`: right
multiplication by a rational point of `M_P` makes `w_t` normalize the torus and changes neither
(the Library's `IsWeylConjugation.exists_mul_levi_mem_normalizerPoints` and
`IsIwasawaCompact.intertwiningOperator_eq_of_weylParameter_eq`), and `ŵ_t` is the element of
minimal length in the coset of its Weyl class modulo `W_P`. For `α ∈ SQ ∖ S` and `λ'` in the open
positive chamber of `P`, `⟨Re ŵ_t λ', α^∨⟩ = ⟨Re λ', ŵ_t⁻¹α^∨⟩`, and `ŵ_t⁻¹α` is a root outside
`M_P`; this pairing is positive for all such `λ'` exactly when `ŵ_t⁻¹α > 0`. Since `ŵ_t⁻¹` maps
`S` into the simple roots, `IsReduced SQ S t` says that `ŵ_t⁻¹α > 0` for all `α ∈ SQ`, that is,
`ŵ_t` is minimal in `W_Q ŵ_t`. So the pairs `(S, t)` with `S ⊆ SQ` and `t` reduced correspond,
by `t ↦ ŵ_t`, to the elements of `Ω(P; Q)`, with `Q_{ŵ_t} = P_S`.

At regular `λ` the parameter `wpar S t λ = ŵ_t λ` is regular for `P_S ∩ M_SQ`, so `Erel` is the
convergent relative series; by linearity
`∑_a coeff S t a λ · Erel SQ S t a (ŵ_t λ) = E^Q_{P_S}(∑_l b_l(λ) M(ŵ_t, λ) v_l, ŵ_t λ)`, which is
`∑_l b_l(λ)` times the summand of the cell `ŵ_t` (item 1). Item 2 then follows from
Proposition 4 (the Library's `StandardParabolicFamily.standardBruhatConstantTerm`), applied to
each `v_l`, and the regular-region identity for `E`.
