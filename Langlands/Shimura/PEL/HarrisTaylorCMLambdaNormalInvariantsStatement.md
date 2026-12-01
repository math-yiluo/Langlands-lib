# Normal-level invariants of the CM λ-adic level cohomology

This module states one proposition,
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.CMHarrisLambdaNormalInvariantsStatement`.
It is about the Library's `λ`-adic cohomology `H^d(S_U ×_F F̄, W)_λ` of the
small levels of the CM unitary similitude Shimura tower, with Harris's
coefficient system `W`, as a functor of levels (`cmHarrisLambdaLevelCohomology`,
module `Langlands.Shimura.PEL.HarrisTaylorCMLambdaTower`). Take sufficiently
small levels `V ≤ U` with `V` normal in `U`. Then restriction from level `U` to
level `V` is injective, and its image is the set of classes at level `V` fixed
by the action of `U`. This is the finite-level comparison
`H^i_et(X_U ×_F F^ac, L_ξ) ≅ H^i_et(X_V ×_F F^ac, L_ξ)^{U/V}` that Harris and
Taylor state on p. 96 of III.2. Nothing is proved here.

## Objects

The binders are the same as those of
`Langlands.Shimura.PEL.HarrisTaylorCMLambdaTower`:

- the CM data `E`, `F`, `A`, `D : CentralSimpleUnitaryData E F A n`, `L`, `τ₀`
  and the Harris signature charts `C`;
- the named premises `preservation` … `htor`, the representability premise `q`,
  `existence`, `geometry`, and coarse rigidity `hRigid` at every small level;
- `[Module.Finite ℚ A]`, a number field `K`, a finite place `p` of `ℚ`, a
  finite-dimensional `K`-vector space `W` with an algebraic representation `ρ`
  of `D.rationalInvolution.baseChange K`;
- the two `HasDerivedCategory` instances, in universes `wS` and `wR`, that the
  published construction carries;
- a place `l : FinitePlacesAbove K p` (written `λ`), with completion
  `K_λ = FiniteCompletion K l.1`, and a degree `degree = d`.

The proposition makes no assumption on `A` beyond those binders; in
particular it does not assume that `A` is a division algebra.

### Notation

Write `G = D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ`, the group in which the
Library's small levels live, and `Γ = Field.absoluteGaloisGroup F`. An object
`U : SmallCMLevel D` is a compact open subgroup `U.obj.subgroup` of `G` that is
sufficiently small. A morphism `V ⟶ U` is a transporter: an element `b` of `G`
with `b⁻¹ V b ⊆ U` (`CompactOpenLevel.Arrow`).

- `H = cmHarrisLambdaLevelCohomology … l degree :
  (SmallCMLevel D)ᵒᵖ ⥤ Action (ModuleCat K_λ) Γ`. Its value at `U` is, by
  definition, the Library's `cmHarrisLambdaCohomology` at `U`, the space
  `K_λ ⊗_R lim_r H^d(X̄_U, ℒ_{U,r})`. Here `R = HarrisCoefficientIntegers K p`,
  `X̄_U` is the level-`U` scheme over `F̄`, and `ℒ_{U,r}` is Harris's lattice
  `harrisLattice ρ p K_U` (for `K_U = inverseOpposite U.obj`) reduced modulo
  `ℓ^r`, `ℓ` the residue characteristic of `p`. For a transporter `b`, `H.map b.op`
  is `(ℓ^{e_b})⁻¹` times the map that pullback along the tower map and the
  lattice map `x ↦ ℓ^{e_b} ρ(b) x` induce (`cmHarrisLambdaLevelCohomology_map`).
  The maps commute with `Γ`.
- For `hVU : V.obj.subgroup ≤ U.obj.subgroup`, `smallCMInclusion D hVU : V ⟶ U`
  is the transporter with element `1`. Write
  `res = (H.map (smallCMInclusion D hVU).op).hom.hom`, the `K_λ`-linear map
  `H(U) → H(V)`.
- If `V.obj.subgroup.subgroupOf U.obj.subgroup` is normal, then for `g ∈ U` the
  arrow `smallCMNormalInverseArrow D U V hVU g : V ⟶ V` has element `g⁻¹`
  (`smallCMNormalInverseArrow_element`, module
  `Langlands.Shimura.PEL.HarrisTaylorCMNormalActions`). Write
  `T_g = (H.map (smallCMNormalInverseArrow D U V hVU g).op).hom.hom`, a linear
  endomorphism of `H(V)`.

## The proposition

```lean
def CMHarrisLambdaNormalInvariantsStatement : Prop :=
  let H := cmHarrisLambdaLevelCohomology D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q p ρ existence geometry hRigid l degree
  ∀ (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal],
    Function.Injective (H.map (smallCMInclusion D hVU).op).hom.hom ∧
    Set.range (H.map (smallCMInclusion D hVU).op).hom.hom =
      {y | ∀ g : U.obj.subgroup,
        (H.map (smallCMNormalInverseArrow D U V hVU g).op).hom.hom y = y}
```

In words: for all small levels `V ≤ U` with `V` normal in `U`, `res` is
injective, and its image is `{y ∈ H(V) | T_g y = y for all g ∈ U}`.

There is no hypothesis on the index `[U : V]`. The coefficients `K_λ` have
characteristic zero, so the index is invertible in them. Since `H` is
level-trivial (`isLevelTrivial_cmHarrisLambdaLevelCohomology`), `T_g` is the
identity for `g ∈ V`, so invariance under all `g ∈ U` is invariance under the
finite group `U/V`.

### Relation to other statements

- The published `HarrisCMLevelInvariantsStatement` (module
  `Langlands.Cohomology.HarrisCMLevelInvariants.Statement`) states the same
  comparison for one coefficient diagram of sheaves of `R'`-modules on the
  tower whose transition along `V ≤ U` is an isomorphism and with `[U : V]` a
  unit of `R'`. It does not apply to `H`. The values of `H` are limits of
  cohomology with the torsion coefficients `ℒ_{U,r}`, in which `[U : V]` need
  not be a unit, followed by extension of scalars to `K_λ`. The transition map
  of the lattices `ℒ_U → ℒ_V` along `V ≤ U` is multiplication by `ℓ^{e}`
  followed by an inclusion, which is not an isomorphism in general.
- The published proposition `CMHarrisLambdaTowerFixedVectorComparison`
  (module `Langlands.Shimura.PEL.HarrisTaylorCMLambdaTower`) is the comparison
  of each `H(U)` with the vectors of the tower `colim_V H(V)` fixed by `K_U`.
  It is expected to follow from this proposition, because every small level
  contains a smaller small level that is normal in it. That implication is not
  proved in this module.

## Why the statement is expected to hold

This argument is derived. It combines the trace morphism of SGA 4 IX 5.1 with
Library facts; neither source states it in this form. Fix `V ≤ U` with `V`
normal in `U`, write `N = [U : V]` and let `π : X̄_V → X̄_U` be the tower map of
the inclusion.

1. *`π` is a finite étale Galois cover with group `U/V`.* The theorem
   `cmGeometricNormalEtaleAction_isFiniteGeometricTorsor_of_dominantCriterion`
   (module `Langlands.Shimura.PEL.HarrisTaylorCMGeometricNormalTorsor`)
   proves, from premises of the kind above, that the action of `U/V` on `X̄_V`
   by the tower maps `σ_g` of the arrows `⟨g⁻¹⟩` is a finite geometric torsor
   over `X̄_U`.
2. *Trace at each torsion stage.* For a finite étale cover and a sheaf `ℱ` on
   `X̄_U`, SGA 4 IX 5.1 defines the trace `tr : π_* π^* ℱ → ℱ`, local for the
   étale topology and equal to the sum map on a split cover. By (5.1.4),
   `tr ∘ π^♯` is multiplication by the degree `N` on `H^d(X̄_U, ℱ)`. Splitting
   `π` by the étale base change along `π` itself, as in the argument of the
   published `HarrisCMLevelInvariantsStatement`, gives
   `π^♯ ∘ tr = Σ_{γ ∈ U/V} σ_γ^♯` on `H^d(X̄_V, π^* ℱ)`. Apply this to
   `ℱ = ℒ_{U,r}` for each `r`. The trace is natural in `ℱ`, so both identities
   pass to `lim_r`, and to `K_λ ⊗_R −`. In `K_λ` the integer `N` is a unit.
   Hence the restriction map
   `K_λ ⊗ lim_r H^d(X̄_U, ℒ_{U,r}) → K_λ ⊗ lim_r H^d(X̄_V, π^* ℒ_{U,r})` is
   injective, with image the classes fixed by every `σ_γ^♯`.
3. *Change of lattice.* The map `res` is this restriction map followed by the
   map that the lattice map `x ↦ ℓ^{e} x : ℒ_U → ℒ_V` induces, divided by
   `ℓ^{e}`. Both lattices are full (`harrisLattice` is a
   `Submodule.IsLattice`), so `ℓ^{e'} ℒ_V ⊆ ℒ_U` for some `e'`. The lattice map
   therefore has an inverse up to multiplication by `ℓ^{e + e'}`, and induces
   an isomorphism after extension of scalars to `K_λ`, in which `ℓ` is a unit.
   Under it, `T_g` corresponds to the deck operator `σ_g^♯`: on coefficients,
   both are given by `ρ` at the element of the arrow `⟨g⁻¹⟩`, which lies in `U`
   and so preserves `ℒ_U` (`harrisLattice_stable`). This correspondence is
   derived from the construction of the transporter maps and is not
   formalized.
4. Together, `res` is injective with image the classes fixed by every `T_g`.
   The inclusion of the image in the invariants is the Lean lemma
   `restrict_invariant` of the second check below; it uses only functoriality
   and level triviality of `H`.

Nothing here uses properness of the levels, finiteness of the cohomology or
the degree `d`.

## Provenance

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*
(2001), III.2, printed p. 96 (PDF p. 104), read on a rendered image of the page
because the text layer omits the displays. For sufficiently small open compact
subgroups `U` of `G(A^∞)` they construct lisse étale `Q_l^ac`-sheaves `L_ξ` on
`X_U`. For `g ∈ G(A^∞)` and `g⁻¹ V g ⊂ U` they obtain morphisms
`g : H^i_et(X_U ×_F F^ac, L_ξ) → H^i_et(X_V ×_F F^ac, L_ξ)`, and write: "If
`V ⊂ U` then we see that
`H^i_et(X_U ×_F F^ac, L_ξ) ≅ H^i_et(X_V ×_F F^ac, L_ξ)^{U/V}`."

The proposition is this isomorphism for the Library's objects:

- `V` is normal in `U`, so that `U/V` is a group.
- The isomorphism is the map `res` of the arrow `V ⟶ U` with element `1`, which
  is the map Harris and Taylor construct for `g = 1`.
- The coefficients are the Library's `λ`-adic coefficients `K_λ`, a finite
  extension of `Q_ℓ`, with Harris's lattices for `W`, not `Q_l^ac` with the
  sheaves `L_ξ`. The levels are the Library's Harris–Taylor CM levels,
  conditional on the premises above.

| Lean | Source |
| --- | --- |
| `(H.map (smallCMInclusion D hVU).op).hom.hom` | the map `g` of Harris–Taylor p. 96 for `g = 1` |
| `{y \| ∀ g : U.obj.subgroup, T_g y = y}` | `H^i_et(X_V ×_F F^ac, L_ξ)^{U/V}`, Harris–Taylor p. 96 |
| injective, with that image | "`≅`", Harris–Taylor p. 96; truth from SGA 4 IX 5.1 |

## Scope

The statement does not cover:

- the colimit over all small levels, the fixed-vector comparison or
  admissibility of the tower;
- non-normal `V ⊂ U`, or the maps attached to `g ∉ U`;
- finite dimensionality or continuity of the cohomology;
- a proof of any premise.

## Registered sources

- `harris-taylor-2001-geometry-cohomology-simple-shimura`: Harris–Taylor 2001,
  PDF SHA-256
  `5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`
  (printed page = PDF page − 8); III.2, printed p. 96 (PDF p. 104), read on a
  rendered image. Provenance.
- `sga4-1973-tome3-deligne-xvii-original-scan`: SGA 4 Tome 3, Lecture Notes in
  Mathematics 305, original scan, PDF SHA-256
  `702fa23766ccec841d31ce0f21dfaacff8d8d31d4153de386587a27a4c01107a`. Exposé IX
  (Artin), §5 "La méthode de la trace", 5.1 with (5.1.1)–(5.1.4), printed
  pp. 36–38 of the exposé. Used only in the argument for truth.

## Formal dependencies and checks

Direct project imports, in Library commit
`3d209067807b75012c2c52fce14a627f396f8342`:

| Module | Lean SHA-256 | Markdown SHA-256 |
| --- | --- | --- |
| `Langlands.Shimura.PEL.HarrisTaylorCMLambdaTower` | `27a85e168c2fe831877766eaf5f3a9464af2cde76f384827f27c8856e92cec2f` | `edae2eba409e6fdf9f1d844b169c867dc311f8ed2385b593cada3b859613d7e7` |
| `Langlands.Shimura.PEL.HarrisTaylorCMNormalActions` | `65100e6267f0b4ed36d9ccf8ac87dfb19a2c5559bb987577a05b66cd04274fe3` | `82b0dbc1e512aab98c7912dbace2eb087dd99357dcb375384dd86900394e9910` |

The first module supplies `cmHarrisLambdaLevelCohomology` and
`smallCMInclusion` (through `HarrisTaylorCMHeckeSchemes`), the second
`smallCMNormalInverseArrow`.

The environment is the project's Lean environment over Mathlib. Checks against
Library `3d209067`, on the Lean file with SHA-256
`d478fc88db0892018ea99391ccc9d20b6b46833262a7799aef8cbd72b4ca48af`:

- The first built the file and inspected
  `CMHarrisLambdaNormalInvariantsStatement`: a `Prop`-valued definition with
  universe parameters `wS` and `wR`, depending only on `propext`,
  `Classical.choice` and `Quot.sound`, with no errors or warnings.
- The second compiled a test file, not part of the Library, against this file.
  It proved, without errors or warnings:
  - `inverseArrow_comp_inclusion`:
    `smallCMNormalInverseArrow D U V hVU g ≫ smallCMInclusion D hVU =
    smallCMInclusion D hVU ≫ restrictedSelfArrow _ U (g⁻¹) _`;
  - `restrict_comp_inverseArrow`: for every level-trivial functor on
    `(SmallCMLevel D)ᵒᵖ`, the map of the inclusion followed by the map of
    `⟨g⁻¹⟩` is the map of the inclusion;
  - `restrict_invariant`: `T_g (res x) = res x` for every `x ∈ H(U)` and every
    `g ∈ U`. This is the inclusion of the image of `res` in the invariants.

This establishes a well-formed statement. It does not prove it.
