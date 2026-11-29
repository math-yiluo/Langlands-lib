# The relative Weyl group, roots and coroots in a Euclidean model of `𝔞_0`

Module `Langlands.Global.StandardChamberEuclideanModel` transfers the relative root datum of a
maximal split torus to the Euclidean model used by
`Langlands.Global.StandardChamberParametrizationStatement` (module
`Langlands.Global.LocalWavePacketMainTermChamberStatement`). The model is a linear isomorphism
`eV : 𝔞_0 = V T ≃ E` onto a finite-dimensional real inner product space `E`. The hypothesis
`hW` says that the inner product it transports is invariant under the relative Weyl group:
`⟪eV (w x), eV (w y)⟫ = ⟪eV x, eV y⟫` for `w` in `relativeWeylGroup i`, acting on `V T` by
`relativeWeylRealAction i`. A character `χ` of `T` becomes its Riesz vector
`rootVectorIn eV χ ∈ E` (module `Langlands.Global.GMFamilyFieldDescent`), the vector with
`⟪rootVectorIn eV χ, e⟫ = χ(eV⁻¹ e)` (`inner_rootVectorIn`, module
`Langlands.Global.GMFamilyFieldDescentAssembly`). The roots of the model are a finite set
`R ⊆ E` with `R = rootVectorIn eV '' relativeRoots i` (hypothesis `hR`).

Throughout, `i : T → G` is a torus of a group scheme `G` over a field `F`. In the second half,
`G` is connected reductive (`hG`), `i` is a maximal split torus (`hi`), and `ν` is a generic
cocharacter (`hν`). `D : RelativeRootReflectionData i` is a choice of integral reflection data
(module `Langlands.GroupScheme.Rational.RootReflectionAssembly`), and `J` is a set of simple
relative roots, `J ⊆ simpleRelativeRoots i ν`.

## Statements

### The Weyl group acting by isometries

- `weylIsometry i eV hW : relativeWeylGroup i →* (E ≃ₗᵢ[ℝ] E)`: the action
  `w ↦ eV ∘ w ∘ eV⁻¹` of the relative Weyl group on `E` by linear isometries.
  `weylIsometry_apply` states `weylIsometry i eV hW w (eV x) = eV (relativeWeylRealAction i w x)`.
- `eval_relativeWeylCharacterAction`: the character action is contragredient to the action on
  `V T`: `(w χ)(w x) = χ(x)`.
- `rootVectorIn_add`, `rootVectorInHom`, `rootVectorIn_sub_zsmul`: `χ ↦ rootVectorIn eV χ` is
  additive, and `rootVectorIn eV (χ - n • ψ) = rootVectorIn eV χ - n • rootVectorIn eV ψ`.
- `rootVectorIn_relativeWeylCharacterAction` (**equivariance**):
  `rootVectorIn eV (relativeWeylCharacterAction i w χ) = weylIsometry i eV hW w (rootVectorIn eV χ)`.
- `span_range_rootVectorIn`: for a split torus the Riesz vectors of the characters span `E`.
- `weylIsometry_eq_reflection` (**reflection lemma**): let `T` be split, let `α ≠ 0` be a
  character, and let `f` be an integer-valued function on characters with `f α = 2`. If `w`
  acts on characters by `χ ↦ χ - f(χ) α`, then `w` acts on `E` as the orthogonal reflection in
  `r_α = rootVectorIn eV α`: `w e = e - (2⟪r_α, e⟫/⟪r_α, r_α⟫) r_α`.
- `intCast_eq_of_reflection`: under the same hypotheses,
  `f(χ) = 2⟪r_α, r_χ⟫/⟪r_α, r_α⟫`.

### The roots, the coroots and the generic point

- `isRootSet_of_eq i hi eV hW D hR`: `R` is a root set (`Langlands.GMFamily.IsRootSet`, module
  `Langlands.LinearAlgebra.GMFamilies`). That is, `0 ∉ R`, `R` is stable under the orthogonal
  reflections in its elements, and the numbers `2⟪β, α⟫/⟪α, α⟫` for `α, β ∈ R` are integers.
- `eV_corootVector i hi eV hW D hα` (**coroots**): for a relative root `α`, the real coroot
  `corootVector D α` (module `Langlands.Global.AdelicTruncatedEisensteinAsymptoticsStatement`)
  satisfies `eV (corootVector D α) = (2 / ‖r_α‖²) • r_α`.
- `genericPoint ν eV = eV (1 ⊗ ν)`, with `inner_rootVectorIn_genericPoint`:
  `⟪rootVectorIn eV χ, genericPoint ν eV⟫ = ⟨χ, ν⟩`.
- `inner_genericPoint_ne_zero i ν hν eV hR`: no element of `R` is orthogonal to the generic
  point.
- `coe_posSet_genericPoint i ν eV hR`: the roots positive at the generic point
  (`Langlands.GMFamily.posSet`) are the Riesz vectors of `positiveRelativeRoots i ν`.
- `coe_positiveSimpleRoots_genericPoint i ν hi eV hR`: the indecomposable roots among them
  (`Langlands.GMFamily.positiveSimpleRoots`, module `Langlands.LinearAlgebra.GMFamilyRootBasis`)
  are the Riesz vectors of `simpleRelativeRoots i ν`.

### The Coxeter model

- `exists_weylIsometry_coxeterSystem i ν hG hi hν eV hW hR`: the relative Weyl group is finite,
  and it has a Coxeter system `cs`, with Coxeter matrix `M` on the simple relative roots
  (`Langlands.Aubert.General.RationalPointFamily.SimpleRoot i ν`), such that in `E`, with
  `posSet R (genericPoint ν eV)` the elements of `R` whose inner product with the generic point
  is positive:
  1. every simple root `r_a` lies in `posSet R (genericPoint ν eV)`;
  2. the simple reflection `cs.simple a` acts by the orthogonal reflection in `r_a`;
  3. `ℓ(w s_a) > ℓ(w)` exactly when `weylIsometry i eV hW w r_a` lies in
     `posSet R (genericPoint ν eV)`;
  4. every element of `positiveSimpleRoots R (genericPoint ν eV)` is some `r_a`.

### Pairings with the real characters of a standard parabolic

- `pair_restrictToTorus_rootVectorIn i ν hG hi hν eV hW D hJ y hα`: for a real character
  parameter `y` of `P_J = Standard.parabolicScheme i ν J` and `α ∈ J`, the restriction of `y` to
  `T` (`restrictToTorus F i ν J`, module `Langlands.Global.ArthurParabolicSpaces`) pairs to `0`
  with `eV⁻¹ r_α`.
- `eq_of_forall_pair_restrictToTorus_eq i ν hG hi hν eV hJ hx hx' h`: two points `x, x'` of
  `standardChamberSpace eV J` are equal if, for every real character parameter `y` of `P_J`,
  the restriction of `y` to `T` has the same pairing with `eV⁻¹ x` and with `eV⁻¹ x'`.

## Proofs

- `weylIsometry`: the conjugate `eV ∘ w ∘ eV⁻¹` preserves the inner product by `hW`, so
  `LinearEquiv.isometryOfInner` makes it a linear isometry equivalence. The monoid
  homomorphism laws follow from those of `relativeWeylRealAction i`.
- `eval_relativeWeylCharacterAction`: write both evaluations as the pairing `pair T` with
  `1 ⊗ χ` (`eval_eq_pair`). Then apply `relativeWeylRealCharacterAction_tmul` and the
  invariance `RealTorusSpace.pair_relativeWeyl` (module
  `Langlands.Geometry.Building.RealTorusInvariantForm`).
- `rootVectorIn_add` and `rootVectorIn_relativeWeylCharacterAction`: both sides have the same
  inner products with every vector of `E`, by `inner_rootVectorIn`. For the equivariance,
  write the test vector as `eV (w x)`. The left side gives `(w χ)(w x) = χ(x)` by
  `eval_relativeWeylCharacterAction`. The right side gives `⟪r_χ, eV x⟫ = χ(x)` because
  `weylIsometry` preserves inner products.
- `span_range_rootVectorIn`: a vector orthogonal to every Riesz vector is killed by every
  character after `eV⁻¹`, so it is `0` by `Langlands.Geometry.Building.eq_zero_of_forall_eval_eq_zero`
  (module `Langlands.Geometry.Building.ReflectionRealizationUniqueness`), which uses that `T` is
  split.
- `weylIsometry_eq_reflection`: put `s = weylIsometry i eV hW w` and `r = r_α`. Equivariance and
  the hypothesis give `s r_χ = r_χ - f(χ) r` for every character `χ`, in particular `s r = -r`.
  Since the Riesz vectors span `E`, induction on the span gives `s e - e ∈ ℝ r`, say
  `s e = e + c r`. Here `r ≠ 0` (`rootVectorIn_eq_zero_iff`, using that `T` is split). Comparing
  `⟪s e, s r⟫ = ⟪e, r⟫` with `⟪e + c r, -r⟫` gives `c = -2⟪r, e⟫/⟪r, r⟫`.
- `intCast_eq_of_reflection`: apply the reflection lemma to `e = r_χ` and compare with
  `s r_χ = r_χ - f(χ) r`. The coefficients of `r ≠ 0` agree.
- `isRootSet_of_eq`: by `hR` every element of `R` is some `r_α` with `α` a relative root. Here:
  - `r_α ≠ 0` because relative roots are nonzero.
  - For `α`, the reflection data `D` give the Weyl element of `D.representative`, which acts by
    `χ ↦ χ - ⟨χ, α^∨⟩ α` (`D.action`) with `⟨α, α^∨⟩ = 2` (`D.pair_self`).
  - By the reflection lemma, the orthogonal reflection of `r_β` in `r_α` is
    `rootVectorIn eV` of the Weyl image of `β`. That image is a relative root
    (`weylAction_mapsTo_relativeRoots`).
  - By `intCast_eq_of_reflection`, `2⟪r_β, r_α⟫/⟪r_α, r_α⟫` is the integer `⟨β, α^∨⟩`.
- `eV_corootVector`: let `s` be the isometry of the reflection of `α` given by `D`. The real
  coreflection formula `D.real_coreflection` (module
  `Langlands.GroupScheme.Rational.RelativeRealCorootProof`) gives `v ↦ v - α(v) α^∨` on `V T`.
  Transported to `E` and evaluated at `r = r_α` (with `α(eV⁻¹ r) = ⟪r, r⟫`), it gives
  `s r = r - ⟪r, r⟫ eV(α^∨)`. The reflection lemma gives `s r = r - 2 r`. Hence
  `⟪r, r⟫ eV(α^∨) = 2 r`, and `⟪r, r⟫ = ‖r‖² ≠ 0`.
- `inner_genericPoint_ne_zero`, `coe_posSet_genericPoint`: by
  `inner_rootVectorIn_genericPoint`, `⟪r_α, genericPoint ν eV⟫` is the integer `⟨α, ν⟩`, which
  is nonzero for relative roots because `ν` is generic. Its sign is that of positivity in
  `positiveRelativeRoots i ν`.
- `coe_positiveSimpleRoots_genericPoint`: a positive root is simple when it is not a sum of two
  positive roots. Additivity of `rootVectorIn eV` carries decompositions in one direction, and
  its injectivity for a split torus (`rootVectorIn_injective`) in the other.
- `exists_weylIsometry_coxeterSystem`: take the finiteness and the Coxeter system of
  `relativeWeylCoxeter` (module `Langlands.GroupScheme.Rational.RelativeWeylCoxeterProof`,
  proving `RelativeWeylCoxeterStatement`). Its realization property gives each simple
  reflection as `χ ↦ χ - f(χ) a` with `f a = 2`, which the reflection lemma turns into the
  orthogonal reflection in `r_a`. It also gives `ℓ(w s_a) > ℓ(w)` exactly when `w a` is a
  positive relative root. Equivariance, `coe_posSet_genericPoint` and injectivity of
  `rootVectorIn eV` translate this into membership of `weylIsometry i eV hW w r_a` in
  `posSet R (genericPoint ν eV)`. Items 1 and 4 follow from `coe_posSet_genericPoint` and
  `coe_positiveSimpleRoots_genericPoint`.
- `pair_restrictToTorus_rootVectorIn`: by `parabolicSpacesComparison` (module
  `Langlands.Global.ArthurParabolicSpacesProof`), the image of `restrictToTorus F i ν J` is
  `corootAnnihilator i D J` (module `Langlands.GroupScheme.Rational.LanglandsDecompositionCones`).
  So the restriction of `y` pairs to `0` with `1 ⊗ α^∨` for `α ∈ J`. By `eV_corootVector`,
  `eV⁻¹ r_α = (‖r_α‖²/2) · corootVector D α`, and `corootVector D α = 1 ⊗ α^∨`.
- `eq_of_forall_pair_restrictToTorus_eq`: choose reflection data by
  `relativeRootReflectionExistence` (module
  `Langlands.GroupScheme.Rational.RootReflectionExistenceProof`). By the definition of
  `standardChamberSpace`, `x = eV v` and `x' = eV v'` with `v, v' ∈ rootAnnihilator T J`.
  `parabolicSpacesComparison` says that `toCharacterDual F i ν J` is injective on
  `rootAnnihilator T J`. Evaluating on the parameters `1 ⊗ χ`, the hypothesis gives
  `toCharacterDual v = toCharacterDual v'`, so `v = v'`.

## Source

The relative root system, its Weyl group and its Coxeter structure are those of A. Borel and
J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), registered as
`borel-tits-1965-groupes-reductifs`, §5, as stated in `RelativeWeylCoxeterStatement`. The
Euclidean model is the setting of `StandardChamberParametrizationStatement`: `𝔞_0` with an inner
product invariant under the relative Weyl group, following J. Arthur, *On a family of
distributions obtained from Eisenstein series II: Explicit formulas*, Amer. J. Math. 104 (1982),
registered as `arthur-1982-eisenstein-distributions-II`, §§1–2. The formula
`α^∨ = 2α/⟪α, α⟫` is the usual identification of the coroots under such an inner product; it
is the first clause of that statement. The reflection lemma and its consequences are the
elementary linear algebra behind these identifications. Here they are derived from the
Library's integral statements: `D.action`, `D.pair_self`, `D.real_coreflection` and
`relativeWeylCoxeter`.
