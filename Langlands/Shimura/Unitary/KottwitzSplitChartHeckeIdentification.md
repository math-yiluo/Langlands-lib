# The base change `f_j` at a split chart as a product of unramified base changes

Let `c` be an unramified chart of size `r + 1` above a prime `p` at which every place of `E`
splits in `K`, `D` a test datum with unramified extension `L` of `ℚ_p` of degree `f j`
(`f = localDegree p θ nfun`), and `B` a spherical base change datum for `D`
(`SphericalBaseChange`, module `KottwitzSphericalBaseChange`). Then `f_j = B.fj` is the base
change of the test function `φ_j = D.phi`. The module `KottwitzSplitChartCoordinates` identifies
`G(ℚ_p)` with `Π_{w upper} GL_{r+1}(K_w) × GL_1(ℚ_p)` (`baseCoordinates`, written `ψ` below). For
each upper place `w`, factor data `F w` (`SplitFactorData`, module
`KottwitzSplitChartMeasureNormalization`) give a factor field `L'_w` of degree `d_w` over `K_w`,
with `(m_w + 1) d_w = f j`, and twisted coordinates `κ_w` with `m_w + 1` components in
`GL_{r+1}(L'_w)`. The module `KottwitzSplitChartTestFunctions` writes `φ_j` as a product of the
factor test functions `factorTestFunction D hsplit F w s` (in the spherical Hecke algebra of
`GL_{r+1}(L'_w)`) and `multiplierTestFunction D` (in that of `GL_1(L)`).

The main theorem of this module identifies `f_j` in the coordinates `ψ` with the product of the
unramified base changes of these factor test functions.

## Main theorem

`complexHeckeFunction_fj_eq_splitProductBaseChange`: let `b_w` be an unramified base change
homomorphism of degree `d_w` from the spherical Hecke algebra of `GL_{r+1}(L'_w)` to that of
`GL_{r+1}(K_w)` (`IsUnramifiedBaseChangeHom (K_w) (L'_w) d_w r b_w`) for every upper place `w`,
and `b₁` one of degree `f j` from `GL_1(L)` to `GL_1(ℚ_p)`. Then for every
`x ∈ Π_{w upper} GL_{r+1}(K_w) × GL_1(ℚ_p)`,

`f_j(ψ⁻¹ x) = splitProductBaseChange D hsplit F b b₁ x
  = (Π_{w upper} b_w(Π_{s ≤ m_w} factorTestFunction_{w,s})(x_w)) · b₁(multiplierTestFunction)(x₁)`.

The product over `s` is the product `(List.ofFn _).prod` in the spherical Hecke algebra. The
hypotheses that `p` is unramified in `K` and that the level is open are those of the test datum
(`D.cmUnramified`, `D.baseOpen`).

Proof. Let `h₁ = f_j ∘ ψ⁻¹` and `h₂ = splitProductBaseChange D hsplit F b b₁`.

1. Both are bi-invariant under the product of the spherical subgroups (`splitBaseLevelSet`).
   For `h₁` this is the bi-invariance of a Hecke function of the level
   (`complexHeckeFunction_mul_left`, `complexHeckeFunction_mul_right`), since `ψ` carries the
   level onto this product (`baseCoordinates_mem_level_iff`). For `h₂` it is the bi-invariance
   of spherical Hecke functions (`sphericalHeckeFunction_mul_left`, `_mul_right`).
2. Both are continuous and compactly supported. `h₁` is locally constant because it is right
   invariant under an open subgroup. Its support lies in finitely many translates of the
   compact product of spherical subgroups (`hasCompactSupport_of_finite_translates`), one for
   each coset in the support of `f_j`. For `h₂` this follows from the same properties of
   spherical Hecke functions (`continuous_sphericalHeckeFunction`,
   `hasCompactSupport_sphericalHeckeFunction`, `hasCompactSupport_prod_apply_mul`).
3. For all parameters `z_w ∈ (ℂˣ)^{r+1}` and `z₁ ∈ (ℂˣ)^1`, the integrals of `h₁` and `h₂`
   against `splitBaseSection r z z₁` for `baseProductHaar` are both equal to

   `(Π_{w upper} Π_{s ≤ m_w} ∫ factorTestFunction_{w,s} · Φ^{L'_w}_{z_w^{d_w}}) ·
   ∫ multiplierTestFunction · Φ^L_{z₁^{f j}}`,

   where `Φ^F_y` is the normalized spherical section `sphericalPrincipalSeriesSection F y`.
   - For `h₁`: `integral_fj_splitBaseSection` (module `KottwitzSplitChartSatakeWeights`)
     writes the integral as `Σ_q φ_j(q) · splitBaseWeight(N(I'.exponent q))`.
     `splitBaseWeight_normCochar` turns each weight into `splitExtensionWeight` at the
     parameters `z_w^{d_w}`, `z₁^{f j}`, and `sum_phi_splitExtensionWeight` evaluates the sum.
   - For `h₂`: Fubini on the product measure (`integral_prod_mul`,
     `integral_fintype_prod_eq_prod`), then `integral_baseChange_mul_section` and
     `integral_listProd_ofFn_mul_section` on each factor.
4. So `h₁ - h₂` is zero by `splitBase_sphericalSeparation`.

## Statements

Generic lemmas.

- `sum_range_mul_of_periodic`: for `f : ℕ → ℤ` of period `P`,
  `Σ_{u < P d} f u = d · Σ_{u < P} f u`.
- `sphericalSectionWeight_fin_one`: on `GL_1`, `sphericalSectionWeight q z ν = z_0^{ν_0}`.
- In the namespace `Langlands.BaseChange`, three facts on `SphericalSeparation` (module
  `SphericalSeparation`):
  - `SphericalSeparation.of_equiv_map`: separation is transported along an isomorphism `e` of
    topological groups carrying the measure and the invariance set, given a function
    `eZ : Z → Z'` of the parameters with `Φ' (eZ z) (e g) = Φ z g`. Unlike
    `SphericalSeparation.of_equiv`, `eZ` need not be a bijection and `Z`, `Z'` may lie in
    different universes. The proof is the same.
  - `SphericalSeparation.prod'`: `SphericalSeparation.prod` for parameter types `Z₀`, `Z₁` in
    different universes. Both are lifted to a common universe with `ULift`, and the lifts are
    removed again with `of_equiv_map` along the identity.
  - `SphericalSeparation.fintype_pi`: separation passes to products indexed by a finite type
    `ι`, with the product weights `Π_i Φ_i(z_i)(g_i)` and the product measure. This is
    `SphericalSeparation.pi` for `Fin (card ι)`, transported along `Fintype.equivFin` by
    `of_equiv_map` (`measurePreserving_piCongrLeft`).
- `hasCompactSupport_of_finite_translates`: a function on a Hausdorff topological group whose
  nonzero values lie in finitely many left translates `s U` of a compact set `U` has compact
  support. `hasCompactSupport_prod_apply_mul`: `x ↦ (Π_i f_i(x_i)) · g(y)` on
  `(Π_i X_i) × Y` has compact support if all `f_i` and `g` have.
- `complexHeckeFunction_mul_left`, `complexHeckeFunction_mul_right`: the complex function of an
  element of the rational Hecke algebra of a level `J` is left and right `J`-invariant.

Spherical Hecke functions of `GL_{r+1}(F)` for a `p`-adic field `F`.

- `continuous_sphericalHeckeFunction`, `hasCompactSupport_sphericalHeckeFunction`,
  `sphericalHeckeFunction_mul_left`, `sphericalHeckeFunction_mul_right`: they are continuous,
  compactly supported and bi-invariant under the spherical subgroup
  (`Hecke.HeckeAlgebra.Corner.toBiInvariant`).
- `exists_satakeCharacter_integral`: for every `z ∈ (ℂˣ)^{r+1}` there is a Satake character `ω`
  at `z` (`satakeCharacter`), and `ω(f) = ∫ f · Φ_z` for every spherical Hecke function `f`
  (`satakeCharacter_eq_integral_sphericalPrincipalSeriesSection`).
- `integral_listProd_ofFn_mul_section`: `∫ (Π_s ψ_s) · Φ_z = Π_s ∫ ψ_s · Φ_z`, since `ω` is
  multiplicative.
- `integral_baseChange_mul_section`: if `b` is an unramified base change homomorphism of degree
  `l` from `E'` to `F'`, then `∫_{GL_{r+1}(F')} b(f) · Φ_z = ∫_{GL_{r+1}(E')} f · Φ_{z^l}`. Here
  `z^l` is the parameter with entries `z_i^l`. Compose the Satake character at `z` with `b`:
  by `IsUnramifiedBaseChangeHom` this gives the Satake character of `E'` at `z^l`
  (`Eigenvalues.power_ofTuple`).

The extension side. Here `t` is a cocharacter point for `b` and `u` is upper unipotent
(`IsCocharacterPoint`, `IsUpperUnipotent`, for the embedding of `L`), and `ℓ_w = placeLabel p θ w`
is the chosen label of `w`.

- `geometricFrobenius_pow_factorCoordinates`: the entries of the `s`-th twisted coordinate
  `κ_w(δ)_s`, mapped to `PadicAlgCl p` by the factor field embedding and moved by the `s`-th
  power of geometric Frobenius, are the entries of the geometric chart of `δ` at the label
  `Frob^s ℓ_w`. This is `geometricFrobenius_pow_factorTensorEmbedding` combined with `hcoord`.
- `factorCoordinates_iwasawa`: `κ_w(t u)_s` is upper triangular with diagonal entries
  `p^{labelledExponent b (Frob^s ℓ_w) k}`. `multiplierFactor_iwasawa`: the multiplier
  coordinate of `t u` is `p^{b_0}`.
- `factorProjection_cocharacterPoint`: the projection to `L'_w` of the `n`-th tensor Frobenius
  translate of a diagonal entry of the upper component of `t` is
  `p^{labelledExponent b (Frob^n ℓ_w) k}`.
- `labelledExponent_periodic`: `n ↦ labelledExponent b (Frob^n ℓ_w) k` has period `m_w + 1`.
  By `hwrap`, the projection at `n + m_w + 1` is the image under `τ` of the projection at `n`.
  `τ` fixes `p`, and `L'_w` has ramification index one, so the exponents agree
  (`ord_prime_zpow`, `factorField_ramificationIndex`).
- `sum_range_labelledExponent`: `Σ_{u < f j} labelledExponent b (Frob^u ℓ_w) k =
  d_w · Σ_{s ≤ m_w} labelledExponent b (Frob^s ℓ_w) k`, from the periodicity and
  `(m_w + 1) d_w = f j`.
- `factorField_residueCardinality`: the residue field of `L'_w` has `q_w^{d_w}` elements
  (`residueCardinality_eq_pow_finrank`; both fields have ramification index one).
- `splitExtensionWeight hΦ D F y y₁ b =
  (Π_w Π_{s ≤ m_w} sphericalSectionWeight q_{L'_w} y_w (labelledExponent b (Frob^s ℓ_w) ·)) ·
  sphericalSectionWeight q_L y₁ b_0`.
- `splitBaseWeight_normCochar`: the base weight of the norm `N b` (with
  `N = normCochar (r + 1) (frobeniusCMPerm hΦ θ) (f j)`) at parameters `z_w`, `z₁` is
  `splitExtensionWeight` of `b` at the parameters `z_w^{d_w}`, `z₁^{f j}`. At `w` the labelled
  exponents of `N b` are `d_w` times the sum over `s ≤ m_w` (`labelledExponent_normCochar`,
  `sum_range_labelledExponent`). Then `sphericalSectionWeight_nsmul`, `_sum` and
  `factorField_residueCardinality` apply. The multiplier exponent of `N b` is `f j · b_0`
  (`normCochar_fst`).
- `SplitExtensionProduct D F = (Π_w Π_{s ≤ m_w} GL_{r+1}(L'_w)) × GL_1(L)`, and
  `splitExtensionCoordinates`, the group isomorphism from the group of the test datum
  (`extensionCoordinatesMulEquiv` followed by the twisted coordinates `κ_w`). Its components are
  `factorCoordinates` and `D.multiplierFactor` (`splitExtensionCoordinates_fst`, `_snd`). No
  topology on the group of the test datum is used.
- `splitExtensionLevel`: the product of the spherical subgroups. It corresponds to the
  extension level `D.extensionSubgroup` (`splitExtensionCoordinates_mem_iff`, from
  `mem_extensionSubgroup_iff_factorCoordinates`), and `splitExtensionQuotientEquiv` is the
  induced bijection of coset spaces.
- `splitExtensionSection D F y y₁ x = (Π_w Π_s Φ^{L'_w}_{y_w}(x_{w,s})) · Φ^L_{y₁}(x₁)`. It is
  right invariant under `splitExtensionLevel` (`splitExtensionSection_mul_right`).
- `extension_canonical_ramificationIndex`: `L` has ramification index one for its canonical
  topological data (`ramificationIndex_eq_canonical` and `D.extension.unramified`).
- `splitExtensionSection_out`: for Iwasawa exponents `I` of the extension level and every coset
  `q`, the section at the coordinates of `q.out` is `splitExtensionWeight` of `I.exponent q`.
  The representative is `t u k` with `k` in the level, and `factorCoordinates_iwasawa`,
  `multiplierFactor_iwasawa` and `sphericalPrincipalSeriesSection_of_isUpperTriangular` apply.
- `splitExtensionHaar`: the product of the normalized spherical Haar measures on
  `SplitExtensionProduct D F`. It is a Haar measure and gives the level volume one
  (`splitExtensionHaar_isHaarMeasure`, `splitExtensionHaar_level`; `isOpen_splitExtensionLevel`).
- `sum_phi_splitExtensionWeight`: for Iwasawa exponents `I` of the extension level,

  `Σ_q φ_j(q) · splitExtensionWeight y y₁ (I.exponent q) =
  (Π_w Π_{s ≤ m_w} ∫ factorTestFunction_{w,s} · Φ^{L'_w}_{y_w}) · ∫ multiplierTestFunction · Φ^L_{y₁}`.

  The coefficients of `φ_j` are moved to the cosets of `splitExtensionLevel`. The sum becomes
  the integral of `φ_j ∘ (splitExtensionCoordinates)⁻¹` times the section
  (`integral_cosetFunction_mul`). This function is the product of the factor test functions
  (`complexHeckeFunction_phi_eq_prod`), and Fubini splits the integral.

The base side.

- `splitBaseLevelSet E K p r`: the product of the spherical subgroups in
  `Π_{w upper} GL_{r+1}(K_w) × GL_1(ℚ_p)`, open, compact and containing `1`
  (`mem_splitBaseLevelSet_iff`, `isOpen_splitBaseLevelSet`, `isCompact_splitBaseLevelSet`,
  `one_mem_splitBaseLevelSet`).
- `splitBase_sphericalSeparation`: the sections `splitBaseSection r z z₁` separate, for
  `baseProductHaar`, the continuous, compactly supported functions that are bi-invariant
  under `splitBaseLevelSet`. Apply `SphericalSeparation.fintype_pi` and `SphericalSeparation.prod'`
  to `sphericalSeparation_generalLinear`.
- `splitProductBaseChange D hsplit F b b₁`: the right side of the main theorem.

## Sources

The unramified base change homomorphism is characterized by the Satake transform
(`IsUnramifiedBaseChangeHom`, module `UnramifiedHecke`, after Henniart–Lemaire, *Changement de
base et induction automorphe pour GL_n en caractéristique non nulle*, Mém. SMF 124 (2011),
I.1.3 and I.3.1). The Satake characters as integrals against normalized spherical sections are
those of the module `SatakePrincipalSeriesSection` (same reference, §I.3). The test function
`φ_j` and its base change `f_j` are those of Kottwitz, *On the λ-adic representations associated
to some simple Shimura varieties*, Invent. Math. 108 (1992), §5 (modules `KottwitzLocalTestDatum`
and `KottwitzSphericalBaseChange`). The identification of `f_j` at a split prime follows no
specific published proof. It is derived from the modules named above.
