# The Matsushima occurrence on the Harris CM tower

The module `Langlands.Shimura.PEL.HarrisCMMatsushimaOccurrenceStatement` defines one
proposition, `CMHarrisMatsushimaOccurrenceStatement`, in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. It states it and does not prove it.

It says that an admissible representation `π_f` of the finite adelic points of the Harris
similitude group with a nonzero fixed vector at the level of `U`, satisfying the embedding and
cohomology condition `IsCohomologicalAutomorphicFinitePart` in the middle degree `r = n − 1`
(module `Langlands.Shimura.Unitary.SimilitudeCohomologicalForms`: an irreducible
`(𝔤, K_∞)`-module with nonzero cohomology in degree `r`, tensored with `π_f`, embeds into the
automorphic forms), occurs in degree `r` of the `λ`-adic cohomology of the Harris CM tower (`CMHarrisMiddleDegreeOccurs`, module
`Langlands.Shimura.PEL.HarrisClozelSimilitudeTransferStatement`). It is the last step of the
route of `RightFrame.ClozelStableDescentOccurrenceStatement`; the module
`Langlands.Shimura.PEL.RightFrame.HarrisClozelStableDescentReduction` proves that it and
`RightFrame.ClozelAutomorphicSimilitudeTransferStatement` imply that statement.

## Variables

The module uses the variables of `Langlands.Shimura.PEL.HarrisClozelSimilitudeTransferStatement`,
in the same order: the totally real field `E`, the CM field `F`, quadratic over `E`, the
imaginary quadratic field `L` with `τ₀ : L → ℂ`, the algebra `A` with `Module.Finite ℚ A`, the
datum `D : CentralSimpleUnitaryData E F A (r + 1)` and Harris's charts `C` for the section
`harrisCMSection E (algebraMap L F) τ₀`; the geometric prerequisites of the tower
(`preservation` through `htor`), the representability `q`, the relative dual statements
`existence` and `geometry` and the rigidity `hRigid`, which define the tower, its `λ`-adic
cohomology and its Hecke multiplicity spaces. Write `n = r + 1` and `GG` for the similitude
group of `D.rationalInvolution`, with `GG(𝔸_f) = D.rationalInvolution.FiniteAdelicPoints`.

## The statement

`CMHarrisMatsushimaOccurrenceStatement.{wS, wR} D C preservation … hRigid` says: if

- `D` is a division algebra (`D.IsDivision`), and
- `3 ≤ n` or the totally real field has a real place other than `C.distinguished` (the
  condition of the Kottwitz statements, as in `ClozelMiddleDegreeOccurrenceStatement`),

then for every number field `K` with an embedding `j : K →+* ℂ`, every representation
`π_f : Representation K GG(𝔸_f) V`, every algebraic representation
`ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W` on a finite-dimensional
`K`-vector space `W`, and every small level `U : SmallCMLevel D` such that

1. `π_f` is admissible (`Langlands.IsAdmissible`: every vector is fixed by an open subgroup,
   and the fixed vectors of every open subgroup form a finite-dimensional space);
2. some nonzero `v ∈ V` is fixed by `π_f(g)` for every `g ∈ (inverseOpposite U.obj).subgroup`,
   the ordinary compact open subgroup `K_U = {g | op g⁻¹ ∈ U}` of `GG(𝔸_f)` attached to `U`,
   which is the level of `cmHarrisLambdaTowerHeckeMultiplicity` at `U`;
3. `IsCohomologicalAutomorphicFinitePart D C j π_f ρ r`: there are an irreducible
   `(𝔤, K_∞)`-module `π_∞` and an injective map `π_∞ ⊗_ℂ (ℂ ⊗_{K,j} V) → 𝒜(GG)`, equivariant
   for `𝔤_ℂ`, `K_∞` and `GG(𝔸_f)`, with `H^r(𝔤, K_∞; π_∞ ⊗ ξ) ≠ 0` for `ξ = ℂ ⊗_{K,j} W`;

the occurrence `CMHarrisMiddleDegreeOccurs.{wS, wR} … ρ π_f U` holds: for every prime `ℓ`, every
choice of the derived-category instances on the étale module sheaves of the tower with
coefficients `HarrisCoefficientIntegers K ℓ` and on `ModuleCat.{0} (HarrisCoefficientIntegers K ℓ)`,
and every place `λ` of `K` above `ℓ`, the fixed-vector comparison in degree `r`
(`CMHarrisLambdaTowerFixedVectorComparison`) implies that the Hecke multiplicity space
`cmHarrisLambdaTowerHeckeMultiplicity` of `π_f ⊗_K K_λ` in degree `r` at `U`,
`Hom_{𝓗(K_U)}((π_f ⊗ K_λ)^{K_U}, H^r(S, W)_λ^{K_U})`, is nonzero.

No other hypothesis is imposed. The statement does not ask `π_f` or `ρ` to be irreducible, or
`ρ` to have regular weight. Kottwitz's form of Matsushima's formula (1992, printed p. 655)
assumes two absolute irreducibilities. For its number field (written `L` there, `K` here),
the coefficient representation is irreducible over `K̄`, and `π_f` is admissible and irreducible
over `K̄`.
The statement here is broader, so the route below does not use Kottwitz's multiplicity formula
for `W^i(π_f)`. It uses the Hecke-equivariant decomposition of the cohomology of the compact
Shimura varieties, which needs neither irreducibility. The degree is fixed to `r` by
hypothesis 3, so no concentration of cohomology in the middle degree is used.

## Route of a proof

Write `π_{f,ℂ} = ℂ ⊗_{K,j} V` and `ξ = ℂ ⊗_{K,j} W`. Write `S_U(ℂ)` for the complex points of the
Shimura variety at level `K_U`, and `𝓗(K_U)` for the Hecke algebra of `K_U`. Let `𝓕_ρ` be the
local system of `K`-vector spaces on `S_U(ℂ)` defined by `ρ`, and `𝓕_ξ = 𝓕_ρ ⊗_{K,j} ℂ` its
complexification, the local system of `ξ`. As `S_U(ℂ)` is a compact manifold (step 1), its
cohomology is finite-dimensional and

```text
H^r(S_U(ℂ), 𝓕_ξ) ≅ H^r(S_U(ℂ), 𝓕_ρ) ⊗_{K,j} ℂ,
```

compatibly with `𝓗(K_U)`. This is the only extension of scalars from `K` to `ℂ` in the route.

1. **Compactness.** As `D` is a division algebra, `GG` is anisotropic modulo its centre.
   Hence `GG(ℚ)\GG(𝔸)` is compact modulo the split centre `A = ℝ_{>0}` (the positive real
   scalars, contained in `K_∞`), and the Shimura varieties are proper.
2. **Adelic uniformization.** The complex points of the tower at level `U` are a disjoint union
   of `#ker¹(ℚ, GG)` copies of the double quotient
   `Sh_U = GG(ℚ)\(GG(𝔸_f)/K_U × GG(ℝ)/K_∞)`, and on each copy the right action of `GG(𝔸_f)`
   is right translation (Harris–Taylor 2001, III.1, printed p. 92, where the group whose
   arithmetic quotients appear is written `G_τ`). Hence `H^r(S_U(ℂ), 𝓕_ξ)` is the direct sum of
   `#ker¹(ℚ, GG)` copies of `H^r(Sh_U, 𝓕_ξ)`, compatibly with `𝓗(K_U)`; Harris–Taylor's form of
   Matsushima's formula (III.2, printed p. 103) keeps this number of copies of each
   contribution. One copy suffices for nonvanishing: `H^r(Sh_U, 𝓕_ξ)` is an
   `𝓗(K_U)`-equivariant direct summand of `H^r(S_U(ℂ), 𝓕_ξ)`. The tower of the Library has to
   be identified in this way with the adelic quotients, compatibly with the Hecke operators of
   `𝓗(K_U)`.
3. **Hecke-equivariant decomposition.** The real scalars `A ⊆ GG(ℝ)` are central, so `ξ` is the
   direct sum of its summands `ξ_ω` on which `A` acts by a character `ω`. Each summand is stable
   under `GG(ℝ)`, and `𝓕_ξ` splits accordingly. For each `ω`, let `𝒜_{ω⁻¹}` be the space of
   automorphic forms on `GG` (smooth, `K_∞`-finite, `Z(𝔤_ℂ)`-finite and fixed by an open
   subgroup of `GG(𝔸_f)`) on which `A` acts by `ω⁻¹`. After a twist by a power of the absolute
   value of the multiplier, `ω⁻¹` is unitary, and the following holds.
   - *Spectral decomposition.* The functions on `GG(ℚ)\GG(𝔸)` on which `A` acts by `ω⁻¹` and
     that are square integrable on the compact quotient `GG(ℚ)A\GG(𝔸)` form a Hilbert direct
     sum `⊕̂_π m(π) H_π` of irreducible unitary representations with finite multiplicities
     (Gelfand–Piatetski-Shapiro, as recalled by Borel–Jacquet 1979, 4.6, printed pp. 196–197;
     Borel–Wallach VII.5.1). Not every `K_∞`-finite vector of this Hilbert sum is an
     automorphic form: smoothness, `Z(𝔤_ℂ)`-finiteness and finite level are further conditions.
   - *Algebraic decomposition of the forms.* `𝒜_{ω⁻¹}` is the algebraic direct sum
     `⊕_π m(π) H_π^{adm}`, where `H_π^{adm}` is the space of smooth vectors of `H_π` that are
     `K_∞`-finite and fixed by an open subgroup of `GG(𝔸_f)`, an irreducible
     `(𝔤, K_∞) × GG(𝔸_f)`-module. Indeed, these vectors are automorphic forms (Borel–Jacquet
     4.6, there for each central character; every automorphic form is cuspidal here, as `GG`
     has no proper parabolic subgroup over `ℚ`). Conversely, let `φ ∈ 𝒜_{ω⁻¹}` be fixed by
     `K_U`, of `K_∞`-types in a finite set and annihilated by an ideal `J` of finite codimension
     in `Z(𝔤_ℂ)`. The orthogonal projections onto the isotypic components `m(π) H_π` commute
     with `GG(𝔸)` and preserve smooth vectors, so they send `φ` to automorphic forms of the same
     type. These lie in a finite-dimensional space (Harish-Chandra's finiteness theorem,
     Borel–Jacquet 4.3(i), printed p. 195) and the nonzero ones are mutually orthogonal, so only
     finitely many are nonzero and `φ` is their finite sum. Hence `𝒜_{ω⁻¹}` is a semisimple
     `(𝔤, K_∞) × GG(𝔸_f)`-module, and every submodule has a complementary submodule.
   - *Cohomology.* By Borel–Wallach VII.5.2, applied to the arithmetic quotients making up
     `Sh_U` (Borel–Jacquet 4.3(2)), `H^r(Sh_U, 𝓕_{ξ_ω})` is the algebraic direct sum
     `⊕_π m(π) H^r(𝔤, K_∞; π_∞^{adm} ⊗ ξ_ω) ⊗ π_f^{K_U}` of finitely many nonzero terms,
     compatibly with `𝓗(K_U)` (in adelic form, Harris–Taylor III.2, printed p. 103, per copy).
     Here `π_∞^{adm}` is the `(𝔤, K_∞)`-module of `K_∞`-finite vectors of `π_∞`; Borel–Wallach
     pass from the smooth vectors of the Hilbert sum to this algebraic sum. With the algebraic
     decomposition of the forms, this is `H^r(𝔤, K_∞; 𝒜_{ω⁻¹}^{K_U} ⊗ ξ_ω)`, as relative
     cohomology commutes with direct sums.
4. **The embedded finite module contributes.** `π_∞` is an irreducible `(𝔤, K_∞)`-module of
   countable dimension. The central subgroup `A ⊆ K_∞` acts on it by a character `ω_∞`
   (Schur's lemma), and `A` acts trivially on `𝔤/𝔨`. A `K_∞`-equivariant cochain with values
   in `π_∞ ⊗ ξ_ω` therefore vanishes unless `ω = ω_∞⁻¹`. So hypothesis 3 gives
   `H^r(𝔤, K_∞; π_∞ ⊗ ξ_{ω_∞⁻¹}) ≠ 0`: only the coefficient summand with compatible
   archimedean central character contributes. The image `M = Ψ(π_∞ ⊗ π_{f,ℂ})` is a
   `(𝔤, K_∞) × GG(𝔸_f)`-submodule of `𝒜_{ω_∞}`. By the semisimplicity of step 3 it has a
   complementary submodule, so `M^{K_U} ≅ π_∞ ⊗_ℂ π_{f,ℂ}^{K_U}` is a direct summand of
   `𝒜_{ω_∞}^{K_U}` with a complement stable under `(𝔤, K_∞)` and `𝓗(K_U)`. Taking relative
   cohomology, the `𝓗(K_U)`-module `H^r(𝔤, K_∞; π_∞ ⊗ ξ_{ω_∞⁻¹}) ⊗_ℂ π_{f,ℂ}^{K_U}` is a direct
   summand of `H^r(Sh_U, 𝓕_ξ)`, hence by step 2 of `H^r(S_U(ℂ), 𝓕_ξ)`. Its first factor is
   nonzero by hypothesis 3, and its second by hypothesis 2. For a nonzero class `c` in the first
   factor, `u ↦ c ⊗ u` followed by the inclusion of one copy is a nonzero `𝓗(K_U)`-linear map
   `π_{f,ℂ}^{K_U} → H^r(S_U(ℂ), 𝓕_ξ)`.
5. **Descent to `K`.** By hypothesis 1, `π_f^{K_U}` is finite-dimensional over `K`, and so is
   `H^r(S_U(ℂ), 𝓕_ρ)`. Therefore `Hom_{𝓗(K_U)}(π_f^{K_U}, H^r(S_U(ℂ), 𝓕_ρ))`, the kernel of a
   `K`-linear map between finite-dimensional spaces, commutes with the extension of scalars
   `K → ℂ` along `j`. Together with the displayed isomorphism, step 4 gives
   `W^r(π_f) = Hom_{𝓗(K_U)}(π_f^{K_U}, H^r(S_U(ℂ), 𝓕_ρ)) ≠ 0`, hence `W^r(π_f) ⊗_K K_λ ≠ 0`
   for every place `λ` of `K`.
6. **`λ`-adic comparison.** The comparison of the étale cohomology of `S_U ×_F F̄` with
   coefficients in the `λ`-adic sheaf of `ρ` with `H^r(S_U(ℂ), 𝓕_ρ) ⊗_K K_λ` is compatible with
   the Hecke operators (Kottwitz 1992, printed p. 655: `W^i(π_f)_λ` "has algebraic meaning").
   It turns step 5 into the nonvanishing of
   `Hom_{𝓗(K_U)}((π_f ⊗ K_λ)^{K_U}, H^r(S_U ×_F F̄, W)_λ)`.
7. **Fixed-vector comparison.** Under `CMHarrisLambdaTowerFixedVectorComparison` in degree `r`,
   the level-`U` cohomology is the space of `K_U`-fixed vectors of the tower cohomology
   `H^r(S, W)_λ`. If this identification is Hecke-equivariant, the space of step 6 is
   `cmHarrisLambdaTowerHeckeMultiplicity` at `U` (module
   `Langlands.Shimura.PEL.HarrisTaylorCMLambdaTower`), which is therefore nonzero. This is
   `CMHarrisMiddleDegreeOccurs`.

None of these steps is proved here. A proof needs the decomposition of step 3 and the
comparison theorem of step 6. It also needs the identification of the Library's tower with the
adelic quotients of step 2 and the Hecke-linearity of the fixed-vector identification of
step 7, compatibly with `𝓗(K_U)`; the module `HarrisTaylorCMLambdaTower` does not state the
latter.

## Sources

Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*, Invent.
Math. 108 (1992), printed p. 655. For a number field `L` (the field `K` here), a
representation `ξ` of `G` on a finite-dimensional `L`-vector space, irreducible over `L̄`, and an
admissible representation `π_f` of `G(𝔸_f)` on an `L`-vector space, irreducible over `L̄`,
Kottwitz defines the
multiplicity space `W^i(π_f) = Hom_{𝓗_K}(π_f^K, H^i(S_K(ℂ), 𝓕))`. He states Matsushima's formula
`W^i(π_f) ⊗_L ℂ ≅ ⊕_{π_∞} m(π_{f,ℂ} ⊗ π_∞) H^i(𝔤, K_∞; π_∞ ⊗ ξ_ℂ)` (citing Borel–Wallach,
VII.5.2), with `ξ_ℂ = ξ ⊗_L ℂ`, `π_{f,ℂ} = π_f ⊗_L ℂ` and `m(π)` the multiplicity in the
automorphic forms transforming under the centre by the central character of `π`. He also defines
the `λ`-adic space `W^i(π_f)_λ = W^i(π_f) ⊗_L L_λ`, with its Galois action. Borel–Wallach,
*Continuous cohomology, discrete subgroups, and representations of reductive groups*, 2nd ed.
(2000), VII.5.1–5.2, printed pp. 147–148: for a cocompact discrete subgroup `Γ` and a
finite-dimensional `G`-module `E`, `L²(Γ\G) = ⊕̂_π m(π, Γ) H_π` (VII.5.1) and
`H^*(Γ; E) = ⊕_π m(π, Γ) H^*(𝔤, K; H_π^∞ ⊗ E)` (VII.5.2), passing from the smooth vectors of the
Hilbert sum to an algebraic sum. Borel–Jacquet, *Automorphic forms and automorphic
representations*, Proc. Sympos. Pure Math. 33, part 1 (1979), 4.3, printed p. 195 (the
decomposition of adelic forms at a finite level into forms on arithmetic quotients, (2), and the
finite-dimensionality of the automorphic forms of a given type, (i)), and 4.6, printed
pp. 196–197 (the theorem of Gelfand and Piatetski-Shapiro: the cuspidal part of `L²` with a
given central character is a discrete sum with finite multiplicities of irreducible closed
invariant subspaces, whose admissible vectors are the cusp forms with that central character).
Harris–Taylor, *The geometry and cohomology of some simple Shimura varieties* (2001), III.1,
printed pp. 91–92 (the moduli tower, its complex points as adelic double quotients and the right
action of `G(𝔸^∞)` as right translation), and III.2, printed pp. 103–104 (Matsushima's formula
for the tower, with each automorphic constituent taken with its multiplicity, and the
semisimplicity of the cohomology as a `G(𝔸^∞)`-module). The statement is derived: it isolates,
from the occurrence clause of `ClozelMiddleDegreeOccurrenceStatement`, the passage from
automorphic forms to the cohomology of the tower.
