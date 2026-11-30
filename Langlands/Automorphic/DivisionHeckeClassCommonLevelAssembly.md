# A common level on a central simple algebra from levels at the places of `Ω`

Module `Langlands.Automorphic.DivisionHeckeClassCommonLevelAssembly`, namespace
`Langlands.Automorphic.DivisionHeckeClass`.

Let `E` be a number field, `A` a finite-dimensional `E`-algebra whose unit group scheme
`G' = Aˣ` is connected reductive, `Ω` a finite set of finite places and `s` charts
`E_p ⊗[E] A ≃ M_{r+1}(E_p)` at the finite places `p ∉ Ω`. The module proves that a set `𝒯` of
irreducible closed invariant subspaces of `L²([G'])` whose members have spherical vectors through
`s_p` at every finite `p ∉ Ω`, and nonzero vectors fixed by one open subgroup `U_v ≤ G'(E_v)` at
each `v ∈ Ω`, has a common open level in `G'(𝔸_{E,f})`. It states this as the proposition
`DivisionCommonLevelOfPlaceLevelsStatement` and proves it (`divisionCommonLevelOfPlaceLevels`).
This is the assembly step by which `DivisionHeckeClassCommonLevelStatement` follows from the
levels at the places of `Ω` (`DivisionHeckeClassPlaceLevelStatement`) and the spherical clause
of `IsInHeckeClass`.

| Declaration | Kind | Source |
| --- | --- | --- |
| `apply_ne_zero` | theorem (proved) | internal |
| `apply_fixed_of_conj_mem` | theorem (proved) | internal |
| `continuous_localChart` | theorem (proved) | internal |
| `divisionL2LocalAction_apply` | theorem (proved) | internal |
| `exists_fixed_of_isCompact_of_localIntegral` | theorem (proved) | internal |
| `commonLevel_of_placeLevels` | theorem (proved) | internal |
| `DivisionCommonLevelOfPlaceLevelsStatement` | definition (statement) | internal |
| `divisionCommonLevelOfPlaceLevels` | theorem (proved) | internal |

## Library notation

The notation is that of `Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement`.

* `G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`, `hG' : IsConnectedReductive G'`.
  `L²([G'])` is `Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E G')` and
  `R' = RestrictionSplitCentre.canonicalL2RightAction E G' centralSplitTorusCharacter hG'` the
  right regular representation of `G'(𝔸_E)` on it.
* `PlaceGroupPoints E G' (.inr v)` is `G'(E_v)`, included into `G'(𝔸_E)` by
  `AdelicGroupPoints.ofPlace E G' (.inr v)`; `FiniteAdelicGroupPoints E G'` is `G'(𝔸_{E,f})`,
  included by `AdelicGroupPoints.ofFinite E G'` with archimedean component `1`.
* `localChart p s : G'(E_p) ≃* GL_{r+1}(E_p)` is the chart at a finite place, and
  `divisionL2LocalAction hG' p s` the representation `k ↦ R' (ofPlace (.inr p) ((localChart p s)⁻¹ k))`
  of `GL_{r+1}(E_p)` on `L²([G'])`.
* `HasSphericalHeckeCharacterOn σ T χ` (module
  `Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationStatement`) says that `T`
  contains a nonzero smooth vector of `σ` fixed by `GL_{r+1}(𝒪_p)`
  (`Correspondence.sphericalSubgroup`) and that the spherical Hecke algebra acts on the fixed
  smooth vectors of `T` by the character `χ`. Only the first clause is used here.
* `FiniteAdelicGL.localIntegral E (r + 1) p` is `GL_{r+1}(𝒪_p)`, equal to the spherical subgroup
  (`FiniteAdelicGL.localIntegral_eq_sphericalSubgroup`).

## Statements

- `apply_ne_zero ρ a hx`: for a representation `ρ` of a group, `ρ a x ≠ 0` if `x ≠ 0` (apply
  `ρ a⁻¹`).
- `apply_fixed_of_conj_mem ρ φ c K H g hg hx`: let `φ : P →* G` be a homomorphism,
  `c : P ≃* M` an isomorphism, `K ⊆ M`, `H ≤ P` and `g ∈ M` with `g⁻¹ c(b) g ∈ K` for `b ∈ H`. If
  `x` is fixed by `ρ (φ (c⁻¹ k))` for all `k ∈ K`, then `ρ (φ (c⁻¹ g)) x` is fixed by `ρ (φ b)`
  for all `b ∈ H`. Proof: with `h = c⁻¹ g`, `b h = h (h⁻¹ b h)` and `c (h⁻¹ b h) = g⁻¹ c(b) g ∈ K`.
- `continuous_localChart p s`: `localChart p s` is continuous; it is
  `FiniteAlgebraUnits.continuous_pointChart` for the topology of `M_{r+1}(E_p)`, which is its
  module topology over `E_p` (the local instance `divisionAssemblyMatrixIsModuleTopology`).
- `divisionL2LocalAction_apply hG' p s k`: `divisionL2LocalAction hG' p s k` is
  `R' (ofPlace (.inr p) ((localChart p s).symm k))`, by unfolding.
- `exists_fixed_of_isCompact_of_localIntegral hG' p s hT hxT hx0 hx H hH`: let `T` be
  `R'`-invariant and let `x ∈ T` be nonzero and fixed by `divisionL2LocalAction hG' p s k` for
  `k ∈ GL_{r+1}(𝒪_p)`. Then for every compact subgroup `H ≤ G'(E_p)` there is a nonzero `y ∈ T`
  with `R' (ofPlace (.inr p) b) y = y` for all `b ∈ H`.
- `commonLevel_of_placeLevels hG' Ω s 𝒯 hirr hsph hlevel`: let every member of `𝒯` be an
  irreducible subrepresentation of `R'` (`hirr`); let every member `T`, at every finite place
  `p ∉ Ω`, have some character `χ` with
  `HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p (s p hp)) T χ` (`hsph`); and for
  every `v ∈ Ω` let some open subgroup `U ≤ G'(E_v)` be such that every member of `𝒯` has a
  nonzero `x` with `R' (ofPlace (.inr v) b) x = x` for `b ∈ U` (`hlevel`). Then there is an open
  subgroup `L ≤ G'(𝔸_{E,f})` such that every member of `𝒯` has a nonzero `x` with
  `R' (ofFinite b) x = x` for all `b ∈ L`.
- `DivisionCommonLevelOfPlaceLevelsStatement` is the proposition
  "for all `E` (`[Field E] [NumberField E]`), `A` (`[Ring A] [Algebra E A] [FiniteDimensional E A]`),
  `r : ℕ`, `hG'`, `Ω`, `s` and `𝒯`, the hypotheses `hirr`, `hsph` and `hlevel` above imply the
  conclusion of `commonLevel_of_placeLevels`", with exactly the hypotheses and conclusion stated
  there. `divisionCommonLevelOfPlaceLevels` proves it by `commonLevel_of_placeLevels`.

No hypothesis says that `A` is central or a division algebra: the charts `s` and connected
reductivity are all the proof uses.

## Proofs

*`exists_fixed_of_isCompact_of_localIntegral`.* The image `H'` of `H` under the chart
`c = localChart p s` is a compact subgroup of `GL_{r+1}(E_p)` (`continuous_localChart`).
`FiniteAdelicGL.exists_conj_mem_localIntegral` (module
`Langlands.Global.FiniteAdelicGL.CompactConjugateIntegral`) gives `g ∈ GL_{r+1}(E_p)` with
`g⁻¹ k g ∈ GL_{r+1}(𝒪_p)` for `k ∈ H'`. By `divisionL2LocalAction_apply`, `x` is fixed by
`R' (ofPlace (.inr p) (c⁻¹ k))` for `k ∈ GL_{r+1}(𝒪_p)`. The vector
`y = R' (ofPlace (.inr p) (c⁻¹ g)) x` lies in `T` by invariance, is nonzero by `apply_ne_zero`,
and is fixed by `R' (ofPlace (.inr p) b)` for `b ∈ H` by `apply_fixed_of_conj_mem` with
`φ = ofPlace (.inr p)` and `K = GL_{r+1}(𝒪_p)`.

*`commonLevel_of_placeLevels`.* Choose for each `v ∈ Ω` an open subgroup `U v` given by `hlevel`,
and put `U v = G'(E_v)` for `v ∉ Ω`. Apply `Langlands.Global.exists_commonLevel` (module
`Langlands.Global.AdelicL2CommonLevel`) to `G'`, `𝒯`, `Ω` and `U`. Its local hypothesis asks, for
`T ∈ 𝒯`, a finite place `v` and a compact subgroup `H ≤ G'(E_v)` (contained in `U v` if
`v ∈ Ω`), for a nonzero vector of `T` fixed by `H` at `v`.

* If `v ∈ Ω`, the vector given by `hlevel` for `U v` is fixed by `H ≤ U v`.
* If `v ∉ Ω`, `hsph` gives a nonzero smooth vector `x ∈ T` fixed by the spherical subgroup for
  `divisionL2LocalAction hG' v (s v hv)`. Since the spherical subgroup is
  `FiniteAdelicGL.localIntegral E (r + 1) v` (`localIntegral_eq_sphericalSubgroup`),
  `exists_fixed_of_isCompact_of_localIntegral` gives the vector, using the invariance of `T`
  (part of `hirr`).

## Implementation notes

As in `Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessReduction`, the unit group
scheme `FiniteAlgebraUnits.groupScheme` is made locally irreducible (`attribute [local irreducible]`
with `set_option allowUnsafeReducibility true`), so that unification compares its arguments
instead of unfolding its construction; the instances it needs are restored as the local instances
`divisionAssemblyUnitsIsAffine` and `divisionAssemblyUnitsSmooth`, from
`FiniteAlgebraUnits.groupScheme_isAffine` and `FiniteAlgebraUnits.groupScheme_smooth`. The
conjugation step is proved for abstract groups (`apply_fixed_of_conj_mem`) and then applied to
the adelic groups, which avoids expensive unification on the concrete adelic terms.

## Provenance

The results are internal to the Library. In the literature, a common level for members of a
Hecke class is read off from the factorization of each member as a restricted tensor product of
local components, with unramified components at almost all places; see the Markdown of
`DivisionHeckeClassCommonLevelStatement`, step 7, after Deligne–Kazhdan–Vignéras 1984, B.1.e.
The proof here avoids the factorization and the comparison of the charts `s_p` with reference
integral structures: at a place `p ∉ Ω` the spherical vector is translated so as to be fixed by an
arbitrary compact subgroup of `G'(E_p)`, which is conjugate into `GL_{r+1}(𝒪_p)` through the chart;
the places are then combined by `Langlands.Global.exists_commonLevel`.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984. Retained source `bdkv-1984-representations-local-field`,
  SHA-256 `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3` (printed page =
  PDF page − 4). B.1.e and its Corollary, printed pp. 80–81: the compact open subgroup with fixed
  vectors, for fixed data outside the exceptional set, whose role the assembly here plays.
