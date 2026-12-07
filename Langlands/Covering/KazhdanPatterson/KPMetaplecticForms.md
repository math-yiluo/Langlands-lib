# Metaplectic forms on the number field Kazhdan–Patterson cover

Kazhdan and Patterson call the automorphic forms on their adelic covers of `GL_r` *metaplectic
forms*. The module `Langlands.Covering.KazhdanPatterson.KPMetaplecticForms` defines them, with
the metaplectic cusp forms, by applying the generic genuine automorphic forms of
`Langlands.Covering.GenuineAutomorphicForms` and the genuine cusp forms of
`Langlands.Covering.GenuineCuspForms` to the projection `kpNumberFieldAdelicProjection` of
`Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicGL`. All declarations are in the
namespace `Langlands.KazhdanPatterson`.

## Setting

`K` is a number field, `n` a positive integer (`[NeZero n]`), `A` a commutative group, and
`D : RestrictedProductCocycleData` a family of local central extensions of `GL_r(K_v)` by `A`,
indexed by the places `v` of `K` and trivial on the tame levels `adelicTameLinearLevel`. The
cocycle extension `D.cocycle.Extension` is the adelic cover, and
`kpNumberFieldAdelicProjection D` is its projection to `AdelicGL K r`. The adelic cover carries
the quotient topology `D.adelicTopology` of `Langlands.Covering.KazhdanPatterson.AdelicTopology`.
Every definition below that needs a topology on the adelic cover uses this one.

The local inputs are kept as hypotheses: each local extension is a topological group, `hOpen`
says that the lifted levels `D.liftedLevel v` are open at almost every place, and `hπ` says that
the local projections are local homeomorphisms. Under these hypotheses
`kpNumberFieldAdelicProjection_isLocalHomeomorph` and
`kpNumberFieldAdelicProjection_isOpenMap` of `KPNumberFieldAdelicGL` show that the projection to
`AdelicGL K r` is a local homeomorphism and an open map, and
`RestrictedProductCocycleData.adelic_isTopologicalGroup` shows that the adelic cover is a
topological group.

## The kernel and the unipotent lifts

- `kpNumberFieldAdelicProjection_ker_commute`: every element of the kernel of the projection
  commutes with every element of the cover. The kernel consists of the coefficients
  (`kpNumberFieldAdelicProjection_eq_one_iff`), which are central (`CentralTwoCocycle.inl_mem_center`).
- `kpNumberFieldAdelicProjection_ker_pow`: if every element of `A` satisfies `a ^ n = 1`
  (`hA`), then every element of the kernel satisfies `x ^ n = 1`.
- `kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`: for a homomorphism
  `σ : RationalGL K r →* D.cocycle.Extension` with
  `hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ`, the
  `UnipotentLiftFamily` given by `UnipotentLiftFamily.ofLocalHomeomorph` of
  `Langlands.Covering.GenuineUnipotentLifts`. Its lifts of the adelic unipotent radicals of the
  standard maximal block parabolic subgroups are the canonical `n`-th power splittings, which are
  continuous because, under the hypotheses `hOpen` and `hπ`, the projection is a surjective
  local homeomorphism, and its kernel is central and killed by `n`. The condition `hA` alone
  would not suffice: a kernel of exponent dividing `n` need not be discrete. By `genuineCuspForms_congr` and `smoothGenuineCuspForms_congr` of
  `GenuineCuspForms`, the cusp forms below do not depend on this choice of lift family.

## Metaplectic forms and cusp forms

Fix a character `ε : A →* ℂˣ` of the coefficients, a homomorphism
`σ : RationalGL K r →* D.cocycle.Extension` and `hr : 0 < r`. The definitions of forms accept
any `σ`; they give the metaplectic forms when `σ` lifts the rational points, as the rational
splittings of the last section do. The cusp forms require this lifting property as `hσ`.

- `IsKPMetaplecticForm D σ ε φ` is `IsGenuineAutomorphicForm` for the projection
  `kpNumberFieldAdelicProjection D`, the inclusion `inl D.cocycle` of the coefficients, the
  character `ε` and the homomorphism `σ`. Such a function `φ` is continuous, satisfies
  `φ (inl a * e) = ε a * φ e` and `φ (σ γ * e) = φ e`, has finite level, is smooth in the
  archimedean directions, is finite under the preimage of the standard maximal compact subgroup
  of the archimedean group and under the centre of the enveloping algebra, and has moderate
  growth.
- `IsKPSmoothMetaplecticForm D σ ε φ` is `IsSmoothGenuineAutomorphicForm` for the same data:
  uniform moderate growth replaces moderate growth, and there is no finiteness condition under
  the archimedean compact subgroup.
- `kpMetaplecticForms D hOpen hπ σ ε hr` and `kpSmoothMetaplecticForms D hOpen hπ σ ε hr` are
  the complex subspaces `genuineAutomorphicForms` and `smoothGenuineAutomorphicForms` of
  functions on the cover; `mem_kpMetaplecticForms` and `mem_kpSmoothMetaplecticForms` identify
  their elements with the functions satisfying the two predicates.

With in addition `𝔸_K / K` compact (`[CompactSpace (AdeleQuotient K)]`, as for the constant
terms), `hA` and `hσ`:

- `IsKPMetaplecticCuspForm D hOpen hπ σ ε hA hσ φ` and
  `IsKPSmoothMetaplecticCuspForm D hOpen hπ σ ε hA hσ φ` are `IsGenuineCuspForm` and
  `IsSmoothGenuineCuspForm` for the lift family `kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`:
  a metaplectic form, or a smooth metaplectic form, whose constant terms vanish along the
  unipotent radicals of all standard maximal block parabolic subgroups.
- `kpMetaplecticCuspForms D hOpen hπ σ ε hr hA hσ` and
  `kpSmoothMetaplecticCuspForms D hOpen hπ σ ε hr hA hσ` are the corresponding subspaces
  `genuineCuspForms` and `smoothGenuineCuspForms`; `mem_kpMetaplecticCuspForms` and
  `mem_kpSmoothMetaplecticCuspForms` identify their elements, and `kpMetaplecticCuspForms_le` and
  `kpSmoothMetaplecticCuspForms_le` place them inside the metaplectic forms.

## The two Kazhdan–Patterson covers

`Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicCover` builds the adelic
Kazhdan–Patterson cover with coefficients `rootsOfUnity n K` from a primitive `n`-th root of
unity in `K` (`hζ`), the determinant twist `c`, and local data `hc`, `ρ`, `hJ`, `s`, `hs`; with the
premises `hcoeff` and `hTor` it has the rational splitting `kpNumberFieldAdelicRationalLift`.
There are two versions: `kpNumberFieldAdelicCocycleData` uses the arithmetic Hilbert symbol, and
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData` uses the Hilbert symbol of Kazhdan and
Patterson, the inverse of the arithmetic pairing. For both, the module specializes the definitions above to
`D` the cover, `A = rootsOfUnity n K` (whose elements are killed by `n`), `σ` the rational
splitting and `hσ` the theorem `kpNumberFieldAdelicProjection_rationalLift` (respectively
`WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift`) of `KPNumberFieldAdelicGL`:

- `kpNumberFieldMetaplecticForms` and `kpNumberFieldSmoothMetaplecticForms`;
- `kpNumberFieldMetaplecticCuspForms` and `kpNumberFieldSmoothMetaplecticCuspForms`, with
  `[CompactSpace (AdeleQuotient K)]`;
- the same four names in the namespace `Langlands.KazhdanPatterson.WeilHilbertSymbol` for the
  cover of the source.

Each takes the local topologies and the hypotheses `hOpen` and `hπ` for that cover, a character
`ε : rootsOfUnity n K →* ℂˣ` and `hr : 0 < r`.

## Comparison with the source

- Kazhdan and Patterson fix an injective character `ε` of the `n`-th roots of unity. The Lean
  definitions allow any character `ε : A →* ℂˣ`; the metaplectic forms of the source are the case
  of an injective `ε` on `rootsOfUnity n K`.
- Kazhdan and Patterson refer to the automorphic forms of Jacquet and Langlands, §10, and
  add that "some further explanation is needed" on the cover. The Lean definitions follow the
  conditions of `Langlands.Covering.GenuineAutomorphicForms`, whose page gives its sources
  (Borel–Jacquet §4.2 and Cogdell for the two notions of automorphic forms), transported to the
  cover through the projection.
- Kazhdan and Patterson remark that their splitting `s_0` over the rational points is not unique
  and that this "will cause us no problems". The specializations use the rational splitting
  `kpNumberFieldAdelicRationalLift` of `KPNumberFieldAdelicCover`; the general definitions take
  the splitting `σ` as an argument. For a given `σ`, the lifts of the unipotent radicals are
  unique, because the kernel is central of finite exponent, so the cusp forms involve no further
  choice.

## Sources and provenance

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), registered
source `kazhdan-patterson-1984-metaplectic-forms`,
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770):

- Introduction, printed p. 36 (PDF p. 3): automorphic forms on the cover, in the sense of
  Jacquet–Langlands [23] §10, are called metaplectic forms;
- §0.2, printed p. 52 (PDF p. 19): an injective homomorphism `ε` from the `n`-th roots of unity to
  `ℂ^×`, local smooth functions with `f_v(ζ g) = ε(ζ) f_v(g)`, and the remark on the
  non-uniqueness of the section;
- §II.1, printed p. 107 (PDF p. 74): in the global setting "we shall fix an injective homomorphism
  `ε`", as in the local case.

The reference [23] is H. Jacquet and R. P. Langlands, *Automorphic forms on GL(2)*, Lecture Notes
in Mathematics 114, Springer (1970). The module is derived: it instantiates the generic
definitions of `GenuineAutomorphicForms`, `GenuineCuspForms` and `GenuineUnipotentLifts` for the
cover of `KPNumberFieldAdelicGL`. PDF page numbers count from one.

`kpNumberFieldAdelicProjection_ker_le_center` expresses centrality as an inclusion of the kernel in the center of the adelic cover.

The rational diagonal identity `rational_diagonalMatrixUnits` identifies the adelic image of a rational diagonal matrix with the diagonal of its principal ideles.
