# Real representations from the Hilbert constituents of a compact Harris quotient

Let `G¹ = HarrisUnitaryGroup n I d` be the Harris norm-one group, `Δ ≤ G¹` a discrete
subgroup with compact quotient `Δ \ G¹`, and `L` a square-integrable realization of
`L²(Δ \ G¹)` (`HarrisUnitaryQuotientL2`) with right translation `L.rightAction`. Let `H` be
a closed subspace of `L²(Δ \ G¹)` that is invariant under right translation. If `H` is
nonzero and has no closed invariant subspaces other than `0` and `H`, this module makes `H`
into a real representation in the sense of the Library's `KottwitzReal.RealRepresentation`.
This is the representation-theoretic input for the real factor `tr π_∞(f_∞)` of the spectral
side of Kottwitz's trace formula (Kottwitz 1992, §4, equation (4.1)). There the
automorphic representations `π` occur in the space of functions on the rational quotient,
and each real component is an irreducible admissible representation of the real group on
which the identity component of the positive split centre acts by the prescribed inverse
coefficient character (printed p. 660); Kottwitz calls these representations essentially
unitary (printed p. 658). That character can have nonunit modulus: for the
one-dimensional coefficient given by the similitude multiplier, positive real scalars `r`
act by `r⁻²`. Accordingly, the representation built here is unitary only on the norm-one
group: the norm-one group acts on `H` by unitary right translation, and this action is
extended to the full real group by a supplied continuous character on the positive scalars,
which need not be unitary.

The construction follows the standard passage from an admissible unitary representation to
its Harish-Chandra module. Its compact-finite vectors are smooth and form an admissible
`(𝔤, K)`-module that differentiates the group action. Here this is checked through the Library's results on the compact-finite smooth
constituent `harrisUnitaryConstituent L H`: the compact-finite smooth functions on
`Δ \ G¹` whose class lies in `H`.

## Two general lemmas

* `hasDerivAt_submodule_of_coe`: a curve with values in a submodule `P` of a complex normed
  space `V` has derivative `f'` in `P` if it has derivative `f'` in `V`, because the norm of
  `P` is the restriction of the norm of `V`.
* `isGKModule_of_linearEquiv`: let `e : W ≃ V` be a linear equivalence that intertwines the
  compact actions `τ` on `W` and `ρ` on `V`. If `(τ, ξ)` is a `(𝔤, K)`-module for a
  Harish-Chandra pair `P` (`HarishChandraPair.IsGKModule`), then so is
  `(ρ, e ∘ ξ(·) ∘ e⁻¹)`. All four conditions of `IsGKModule` (finiteness, weak continuity,
  differentiation along tangent curves, covariance) transfer along `e`.

## The unitary representation on `H`

The hypotheses are: `H` complete, `hHi` (invariance of `H` under right translation), and
for the later results `hH0 : H ≠ ⊥` and `hHirr` (every closed invariant subspace of `L²`
contained in `H` is `0` or `H`).

* `constituentAction L H hHi`: right translation restricted to `H`, the Library's
  `restrictAction` of `L.rightAction` to `H`. Its values in `L²` are those of right
  translation (`coe_constituentAction_apply`).
* `inner_constituentAction`, `norm_constituentAction_apply`,
  `continuous_constituentAction_apply`: it is unitary and strongly continuous, inherited
  from `L.inner_preserving` and `L.orbit_continuous`.
* `isContinuousRepresentation_constituentAction`: it is jointly continuous. This is the
  Library's `TemperedComponent.isContinuousRepresentation_of_dense`, applied to the whole
  space and the contraction bound `‖π(g)‖ ≤ 1`.
* `isTopologicallyIrreducible_constituentAction`: under `hH0` and `hHirr` it is
  topologically irreducible. A closed invariant subspace of `H` maps to a closed invariant
  subspace of `L²` inside `H`.
* `isAdmissible_constituentAction`: it is admissible for the norm-one compact subgroup
  `harrisUnitaryCompact n I d`. This is the Library's `harrisUnitary_isAdmissible` for
  strongly continuous irreducible unitary representations of the Harris norm-one group.

## The compact-finite vectors of `H`

From here on `π` is the differentiated right translation on the smooth quotient
(`IsHarrisUnitarySmoothQuotientDifferential`), `1 < n`, `Δ` is discrete and `Δ \ G¹` is
compact.

* `constituentClass L H`: the class map from `harrisUnitaryConstituent L H` to `H`, the
  restriction of `L.smoothEmbedding`. It is injective (`constituentClass_injective`).
  It intertwines the compact action on the constituent with `constituentAction`
  (`constituentClass_compact`, packaged as `constituentClassIntertwining`).
* `constituentClass_mem_kFinite`: its values are compact-finite vectors of `H`, since the
  constituent is a `(𝔤, K)`-module (`harrisUnitaryConstituent_isGKModule`) and finiteness
  transfers along injective intertwiners.
* `mem_range_constituentClass`: conversely, every compact-finite vector of `H` is the class
  of an element of the constituent. Its image `W` is a compact-finite subrepresentation of
  `H`. It is stable under tangent derivatives, by `hasDerivAt_harrisUnitary_rightAction`,
  which differentiates right translation of smooth classes in the norm of `L²`. The
  Library's `harrisAdmissibleClosure`, for the admissible unitary representation `H`,
  shows that every compact-finite vector in the closure of `W` lies in `W`. The closure of
  `W` is all of `H`, because the image of `W` in `L²` is the class space of the
  constituent and `harrisUnitaryConstituentDense` (Wallach, §3.3.5) shows it is dense in
  `H`.
* `constituentKFiniteEquiv`: hence the constituent is linearly equivalent to the
  compact-finite vectors `kFiniteVectors` of `H` for `harrisUnitaryCompact n I d`
  (`coe_constituentKFiniteEquiv`).
* `constituentLie`: the differentiated action `π` on the constituent, transported along this
  equivalence to the compact-finite vectors of `H` (`constituentLie_equiv`).
* `isGKModule_constituentLie`: with the compact action on the finite-vector
  subrepresentation, it is a `(𝔤, K)`-module for `harrisUnitaryStabilizerPair n I d`. This
  is `isGKModule_of_linearEquiv` applied to `constituentKFiniteEquiv` and
  `harrisUnitaryConstituent_isGKModule`.
* `hasDerivAt_constituentLie`: for a curve `γ` tangent to `Y` at the identity
  (`IsHarrisUnitaryTangent γ Y`) and a compact-finite vector `x` of `H`, right translation
  `t ↦ γ(t) · x` has derivative `constituentLie Y x` at `0` in the norm of `L²`
  (`hasDerivAt_harrisUnitary_rightAction`).

## The real representation

Now let `D` be central simple unitary data over a CM field `F` with totally real subfield
`E`, `C` Harris signature charts for `D`, and `Δ` a discrete cocompact subgroup of the
Harris norm-one group at the distinguished place `C.distinguished`. The further data are a
proof `hpos` that the similitude multiplier is positive on the norm-one group, a
character `χ` of the centre of the real group with derivative `s` along the positive real
scalars (`hχ'`), and continuity `hχ`.

* `KottwitzReal.constituentRealRepresentation D C L π hπ H hHi hH0 hHirr hpos χ s hχ hχ'`
  (definition): the Library's `harrisNormOneRealRepresentation`, with the identity
  reindexing of the real places, applied to `constituentAction` with its continuity,
  irreducibility and admissibility, to `constituentLie` with `isGKModule_constituentLie`,
  and to `hasDerivAt_constituentLie` restricted to `H` by `hasDerivAt_submodule_of_coe`. Its
  space is `H`. The real group acts through the Harris norm-one chart on norm-one elements
  and through `χ` on the positive real scalars. The rank hypothesis `1 < n` is
  `D.rank_gt_one`.
* `KottwitzReal.constituentRealRepresentation_action_normOne`: for a norm-one element `g`,
  the action of `g` is `constituentAction` at `harrisNormOneChart D C hpos g`. This is the
  Library's `transportNormOneAction_apply_normOne`.

## Sources

* R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), §4, equation (4.1).
* N. R. Wallach, *Real reductive groups I*, Academic Press 1988, §3.3.5 (density of the
  compact-finite smooth vectors), the source cited by `harrisUnitaryConstituentDense`.
