# Extensions of `Γ` by `u` with cohomologous cocycles are isomorphic

Module `Langlands.Endoscopy.Rigid.GerbeUniqueness`, namespace `Langlands.Endoscopy.Rigid`.

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
559–632, §3.2 (printed p. 572): an extension `1 → u → W → Γ → 1` with a continuous section is
determined up to isomorphism by the class of its `2`-cocycle, and the canonical class
`ξ ∈ H²(Γ, u)` determines the extension up to isomorphism. Kaletha states this in one sentence;
this module supplies the argument for the extensions `UExtension F K` of
`Langlands.Endoscopy.Rigid.Gerbe` and for the level-wise description of the canonical class in
`UExtension.IsCanonical`.

`F` is a field and `K` a Galois extension, `Γ = Gal(K/F)`. For an extension `W`, a section is
`s : Γ → W` with `proj (s σ) = σ`, and its cocycle `ξ : Γ → Γ → u(K)` is given by
`incl (ξ σ τ) = s σ · s τ · s(στ)⁻¹`.

## Declarations

Coordinates relative to a section (namespace `UExtension`):

- `proj_incl_eq_one`, `exists_incl_eq_of_proj_eq_one`: `incl` lands in, and its range is, the kernel
  of `proj`.
- `isClosedEmbedding_incl`: `incl` is a closed embedding (`u(K)` compact, `W` Hausdorff).
- `coord s w : U F K` is the `u`-coordinate of `w`, with
  `incl_coord_mul : incl (coord s w) · s (proj w) = w`; `coord_incl_mul` gives
  `coord s (incl x · s σ) = x`, `proj_incl_mul` gives `proj (incl x · s σ) = σ`, and
  `continuous_coord` shows `coord s` is continuous for continuous `s`.
- `section_mul_incl : s σ · incl x = incl (σ x) · s σ`,
  `section_mul_section : s σ · s τ = incl (ξ σ τ) · s (στ)`, and
  `incl_mul_section_mul : incl x · s σ · (incl y · s τ) = incl (x · σ y · ξ σ τ) · s (στ)`.
- `cocycle_identity : σ ξ(τ, ρ) · ξ(σ, τρ) = ξ(σ, τ) · ξ(στ, ρ)`.

Transport between extensions:

- `transport s t w = incl' (coord s w) · t (proj w)` for sections `s` of `W` and `t` of `W'`,
  with `transport_incl_mul`, `transport_mul` (it is multiplicative when `s` and `t` have the
  same cocycle), `transport_transport` (transport back is inverse) and `continuous_transport`.
- `exists_mulEquiv_of_sections`: if continuous sections `s` of `W` and `t` of `W'` have the same
  cocycle `ξ`, there is a group isomorphism `e : W ≃* W'`, continuous with continuous inverse,
  with `e ∘ incl = incl'` and `proj' ∘ e = proj`.
- `twist_cocycle`: for `b : Γ → u(K)` the section `σ ↦ incl (b σ) · s σ` has cocycle
  `b σ · σ b(τ) · ξ σ τ · b(στ)⁻¹`.
- `continuous_cocycle`: the cocycle of a continuous section is continuous on `Γ × Γ`.

Passage to the limit:

- `levelProj_smul` from `LevelTopology` gives equivariance. `transitionU_levelProj` gives
  compatibility with the transition maps.
- `mul_inv_eq_of_mul_inv_mul_eq`: an identity in commutative groups used below.
- `IsTwoCocycle.mul_inv`: the pointwise quotient of two locally constant `2`-cocycles is one.
- `isTwoCocycle_levelProj`: the image at a level of a continuous cocycle with values in `u(K)`
  is a locally constant `2`-cocycle.
- `levelCoboundarySet c i` is the set of locally constant `z : Γ → u_i(K)` with
  `levelProj i (c σ τ) = σ z(τ) · z(στ)⁻¹ · z(σ)`.
  `transitionU_comp_mem_levelCoboundarySet` maps it to lower levels, and
  `finite_levelCoboundarySet` shows it is finite when it is nonempty and the locally constant
  crossed homomorphisms `Γ → u_i(K)` are finitely many.
- `exists_continuous_of_levelCoboundarySet` (`[IsSepClosed K] [CharZero K]`): if every
  `levelCoboundarySet c i` is finite and nonempty, there is a continuous `b : Γ → u(K)` with
  `c σ τ = σ b(τ) · b(στ)⁻¹ · b(σ)`.

Main result:

- `exists_mulEquiv_of_isCanonical` (`[IsSepClosed K] [CharZero K]`): two extensions `W`, `W'`
  with `W.IsCanonical inv` and `W'.IsCanonical inv` are isomorphic in the sense of
  `CanonicalExtensionUniquenessStatement` (continuous isomorphism with continuous inverse,
  identity on `u` and on `Γ`), under three hypotheses on the finite levels:
  `hfin`, finiteness of the locally constant crossed homomorphisms `Γ → u_i(K)`;
  `hcob`, a locally constant `2`-cocycle `Γ × Γ → u_i(K)` all of whose pairings with the
  characters `a · N_{E/F}` have invariant `0` is a coboundary (one direction of
  `LevelSecondCohomologyStatement`); and `hdiff`, if `f` and `f'` represent classes with the
  same invariant `q` then `f / f'` represents a class of invariant `0`.

## Proofs

The coordinate lemmas use exactness `range incl = ker proj` and the conjugation axiom
`conj_incl` of `UExtension`: `coord s w` is `Function.invFun incl (w · s(proj w)⁻¹)`, which is
a preimage because `w · s(proj w)⁻¹` lies in the kernel. Continuity of `coord s` follows from
the closed embedding `incl` (`Continuous.isClosedEmbedding`, as `u(K)` is compact by
`compactSpace_U`): `incl ∘ coord s` is `w ↦ w · s(proj w)⁻¹`. The cocycle identity compares the
two expressions of `s σ · s τ · s ρ` as `incl(·) · s(στρ)` and cancels by injectivity of
`incl`.

`transport_mul` writes `w₁ = incl x₁ · s σ₁`, `w₂ = incl x₂ · s σ₂` and computes both sides with
`incl_mul_section_mul` for `(W, s)` and `(W', t)`; they agree because the cocycles are equal.
In `exists_mulEquiv_of_sections` the identity `e ∘ incl = incl'` uses `s 1 = incl (ξ 1 1)` and
`t 1 = incl' (ξ 1 1)`, obtained from the cocycle formula at `(1, 1)`.

`finite_levelCoboundarySet`: fixing `z₀` in the set, `z ↦ z · z₀⁻¹` is injective into the
crossed homomorphisms, because two cochains with the same coboundary differ by a crossed
homomorphism (the identity `mul_inv_eq_of_mul_inv_mul_eq`).

`exists_continuous_of_levelCoboundarySet`: in the compact space `Γ → u(K)` (product
topology, `compactSpace_U`) let `A_i` be the set of `b` whose image `σ ↦ levelProj i (b σ)`
lies in `levelCoboundarySet c i`. It is closed, as the preimage under a continuous map of a
finite subset of the Hausdorff space `Γ → u_i(K)`. It is nonempty: lift an element of
`levelCoboundarySet c i` pointwise by `levelProj_surjective_of_charZero`. The sets decrease along the order
(`transitionU_comp_mem_levelCoboundarySet`) and are directed by `Level.sup'`, so
`IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed` gives `b` in all of them.
Each projection of `b` is locally constant, so `b` is continuous by `continuous_of_levelProj`,
and the coboundary identity holds at every level, hence in `u(K)` by `U.ext_levelProj`.

`exists_mulEquiv_of_isCanonical`: let `s, ξ` and `s', ξ'` be the sections and cocycles given
by `IsCanonical` and `c = ξ / ξ'`. At each level, `c` maps to a locally constant `2`-cocycle
(`isTwoCocycle_levelProj`, `IsTwoCocycle.mul_inv`); the pairings of `ξ` and `ξ'` with
`a · N_{E/F}` both have invariant `-a/n`, so by `hdiff` the pairings of `c` have invariant `0`
and by `hcob` it is a coboundary, i.e. `levelCoboundarySet c i` is nonempty. With `hfin`
it is finite (`finite_levelCoboundarySet`), and `exists_continuous_of_levelCoboundarySet`
gives a continuous `b` with `ξ / ξ' = δb`. By `twist_cocycle` the continuous section
`σ ↦ incl' (b σ) · s' σ` of `W'` has cocycle `ξ`, and `exists_mulEquiv_of_sections` gives the
isomorphism.
