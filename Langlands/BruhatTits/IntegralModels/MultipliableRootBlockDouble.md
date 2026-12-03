# A retraction of a multipliable root group adapted to the lattice charts

Module `Langlands.BruhatTits.IntegralModels.MultipliableRootBlockDouble`. All declarations are
at an arbitrary universe `u`.

## Setting

`F` is a nonarchimedean local field, `K = inertiaFixedField F`, `G` an affine group over `K`
with building data `B`, and `a` a relative root with `2a` a relative root. Valued unitary
coordinates `P` (`ValuedUnitaryRootGroupCoordinates`) consist of fields `K ⊆ E ⊆ L`
(`E = P.base`, `L = P.extension`), with `E/K` finite separable and `L/E` separable quadratic
with conjugation `σ`, and of a coordinate inclusion `P.inclusion : R_{E/K} U_{L/E} → G`.

Write `X = U_{L/E}`, a group over `E`, and `Z = U^0_{L/E}` for its central subgroup `u = 0`.
The group `X(E)` is the group `rationalParameters E L` of parameters `(u, v) ∈ L²` with
`v + σ(v) = u σ(u)`. The equivalence `P.pointsEquiv` identifies the group `(R_{E/K} X)(K)` of
rational points of the Weil restriction (`P.weilGroup`) with `X(E)`. The coordinate point of a
parameter `p ∈ X(E)` is the point of `G(K)` that is the image under `P.inclusion` of the
rational point `P.pointsEquiv.symm p` of `R_{E/K} X`.

The valuation `ω` on `L`, the element `t = traceOneMax` (a trace-one element of `L` of maximal
valuation `μ`, the one used by the lattice charts), the depths `r' = P.latticeDepth y r` and
`s = 2 P.latticeDepth y (r/2)`, and the block model `P.blockModel y r` are as in
`MultipliableRootBlockModels`. The filtration subgroups are
`X(E)_{r'} = {(u, v) ∈ X(E) : ω(v) ≥ 2r' + μ}` and `Z(E)_s = {(0, v) ∈ Z(E) : ω(v) ≥ s + μ}`,
and `X(E)_{r'} · Z(E)_s` is `P.normalizedValuation_isRamified.filtrationProduct r' s`.
`P.IsDoubleRootCentral` (module `MultipliableRootGroupDoubleCoordinates`) says that the
coordinate point of a parameter `(u, v)` lies in `U_{2a}(K)` exactly when `u = 0`
(`mem_rootGroupPoints_double_iff`, module `MultipliableRootBlockModels`).

`Q` denotes valued unitary coordinates with a Heisenberg normal form
(`ValuedUnitaryHeisenbergCoordinates`, module `MultipliableRootGroupHeisenbergCoordinates`):
coordinates `P = Q.coords`, representatives `j_U : Q.U → G` and `j₂ : Q.U₂ → G` of the root
groups of `a` and `2a`, a Heisenberg normal form `Q.normalForm` with inclusion `incl : Q.U₂ → Q.U`, and chart
data `Q.chartData` (`UnitaryChartData`, module `RootHeisenbergRetraction`) consisting of
`K`-linear maps `A : L → K^d` (bijective) and `B : L → K^m`, a `K`-bilinear map
`H : L × L → K^m` and a homomorphism `ψ : R_{E/K} U_{L/E} → Q.U` with `ψ ≫ j_U = P.inclusion`.
In formulas, `B(…)` always denotes this chart map; the building data are not applied to
arguments. `Q.IsChart` says that `ψ` sends the rational point `P.pointsEquiv.symm (u, v)` of
`R_{E/K} X` to the chart point `incl(B v + H(u, u)) · sec(A u)` of the normal form, a rational
point of `Q.U`.

Compositions are described in the order of application. Every composite below starts from the
rational point `Q.parameterPoint p = P.pointsEquiv.symm p` of the Weil restriction
`R_{E/K} X`; `ψ` takes it to a rational point of `Q.U`, the retraction takes a point of `Q.U`
to a point of `Q.U₂`, `incl` takes that back to `Q.U`, and `j_U` takes a point of `Q.U` to a
point of `G(K)`.

## Statements

In namespace `Langlands.Geometry.Building`:

- `mem_filtration_double_of_mem_filtrationBlock B y a h2 hr hg hg2`: for `r ≥ 0`, a point of the
  block `U_{a,y,r} U_{2a,y,r}` that lies in `U_{2a}(K)` lies in `U_{2a,y,r}`.

In namespace `Langlands.Geometry.Building.ValuedUnitaryRootGroupCoordinates`:

- `mem_blockModel_integralPoints_iff P y r g`: a rational point `g` of `R_{E/K} X` (a `K`-point
  of the Weil restriction) is an integral point of the block model `P.blockModel y r` if and
  only if its parameter `P.pointsEquiv g ∈ X(E)` lies in `X(E)_{r'} · Z(E)_s`
  (`P.normalizedValuation_isRamified.filtrationProduct r' s`).
- `exists_central_mem_filtration P hP h2 y hr p hw`: if `hP : P.IsDoubleRootCentral`, `r ≥ 0`
  and the coordinate point of the parameter `p = (u, v)` lies in the block
  `U_{a,y,r} U_{2a,y,r}`, then there is a parameter `p₀` with `p₀.first = 0`,
  `p₀.second = v - t u σ(u)`, whose coordinate point lies in `U_{2a,y,r}`.
- `pointsEquiv_symm_eq`: for a parameter `p ∈ X(E)`, the rational point `P.pointsEquiv.symm p`
  is obtained by applying first `(unitaryRationalPointsEquiv E L).symm`, which gives the
  `E`-point of `X = U_{L/E}` with parameter `p`, and then
  `(AffineWeil.sectionsEquiv K E U_{L/E}).symm`, which gives the corresponding `K`-point of
  `R_{E/K} X`.

In namespace `Langlands.Geometry.Building.ValuedUnitaryHeisenbergCoordinates`:

- `conjugationLinear Q`: the conjugation of `L/E` as a `K`-linear map.
- `correctionForm Q` and `correctionForm_apply`: the `K`-bilinear map
  `(y, y') ↦ -(H(y, y') + B(t y σ(y')))` from `L × L` to `K^m`.
- `correctionCoeff Q` and `quad_correctionCoeff`: the coefficients `c s t ∈ K^m`, the values of
  `correctionForm` on the images under `A⁻¹` of the standard basis vectors `δ_s`, `δ_t` of
  `K^d`; they satisfy `quad K c (A u) = correctionForm u u` for every `u ∈ L`.
- `retraction Q`: the morphism of schemes `Q.U.X ⟶ Q.U₂.X` given by
  `HeisenbergNormalForm.retraction` (module `RootHeisenbergRetraction`) for the normal form of
  `Q` and these coefficients.
- `parameterPoint Q p`: the rational point `Q.coords.pointsEquiv.symm p` of the Weil
  restriction `R_{E/K} X` attached to a parameter `p ∈ X(E)`.
- `parameterPoint_comp_retraction hQ p` (for `hQ : Q.IsChart` and `p = (u, v)`): applying to
  `Q.parameterPoint p` first `ψ`, then the retraction and then `incl` gives `incl` of the
  rational point of `Q.U₂` with vector coordinates `B(v - t u σ(u))`.
- `parameterPoint_of_first_eq_zero hQ p hp` (for `hQ : Q.IsChart`): if `p = (0, v)`, applying
  `ψ` to `Q.parameterPoint p` gives `incl` of the rational point of `Q.U₂` with vector
  coordinates `B v`.
- `map_parameterPoint_comp_jU p`: applying to `Q.parameterPoint p` first `ψ` and then `j_U`
  gives the coordinate point of `p` in `G(K)`.
- `retraction_comp_eq hQ p p₀ h0 hsec` (for `hQ : Q.IsChart`): if `p = (u, v)` and
  `p₀ = (0, v - t u σ(u))`, applying to `Q.parameterPoint p` first `ψ`, then the retraction,
  then `incl` and then `j_U` gives the coordinate point of `p₀` in `G(K)`.
- `retraction_mem_filtration hQc hQ h2 y hr p hw` (for `hQc : Q.coords.IsDoubleRootCentral`,
  `hQ : Q.IsChart` and `r ≥ 0`): if the coordinate point of `p` lies in the block
  `U_{a,y,r} U_{2a,y,r}`, applying to `Q.parameterPoint p` first `ψ`, then the retraction, then
  `incl` and then `j_U` gives a point of `U_{2a,y,r}`.

## Mathematical origin

The models of the block `U_{a,x,r} U_{2a,x,r}` are restrictions of scalars of the unitary lattice
models `𝒳_{r',s}` of Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), §C.4
(printed pp. 699–701), literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`. In KP
§C.4 the base field of the separable quadratic extension is written `K`, the groups are
`U_{L/K}` and its central subgroup `U^0_{L/K}`, and the lattices are written
`X(K)_r · Z(K)_s`. In the present module the quadratic extension is `L/E`: the base field of
§C.4 is `E = P.base`, not the field `K = inertiaFixedField F` over which `G` is defined, the
groups of §C.4 are `X = U_{L/E}` and `Z = U^0_{L/E}`, and the lattices are
`X(E)_{r'} · Z(E)_s`.

In this notation, the coordinate change `(u, v) ↦ (u, v - u σ(u) λ)` of KP (C.4.1) is defined
for every trace-one element `λ` of `L`. KP Lemma C.4.2 (printed p. 700) says that, for
`r' ∈ J_{a/2a}` and `s ∈ J_{2a}` (the sets of jumps of the filtrations of `X(E)/Z(E)` and of
`Z(E)`) with `s ≤ 2r' + 1/2`, this coordinate change identifies `X(E)_{r'} · Z(E)_s` with the
product of the lattices `{u ∈ L : ω(u) ≥ r'}` and `{x ∈ L : x + σ(x) = 0, ω(x) ≥ s + μ}`. Its
proof uses `ω(λ) = μ`, that is, `λ` in the set `L^{tr=1,max}` of trace-one elements of maximal
valuation `μ` of KP (2.8.1)–(2.8.2) (printed p. 111); this is the choice made in KP Corollary
C.4.3 (printed p. 701), and for a trace-one element of smaller valuation the identification can
fail. The Library's lattice charts use such an element, `traceOneMax`, with `t + σ(t) = 1` and
`ω(t) = μ` (`traceOneMax_add`, `omega_traceOneMax`, module `SU3RootUnitaryLattices`). The
Library's form of the lemma is `exists_fieldPoint_iff` (module `SU3RootUnitaryIntegralModel`),
stated for a quadratic extension and its base field and applied here to `L/E`: for `s ≤ 2r'`,
the group `X(E)_{r'} · Z(E)_s` consists of the field points of the coordinate data
`latticeData r' s` whose coordinates `(a, b)` lie in the integers of `E`; such a field point
`(u, v)` has `u = Σ aᵢ eᵢ` for the basis `eᵢ` of the data and `v = b f + t u σ(u)` for its
central element `f` (`first_fieldPoint`, `second_fieldPoint`).

A point of `G(K)` enters this picture in two steps (KP Construction 2.9.16, display (2.9.3),
printed p. 117, and the proof of KP Proposition C.5.1, printed pp. 703–704): a `K`-point of
the Weil restriction `R_{E/K} X` is an `E`-point of `X`, that is, a parameter in `X(E)`, and
`P.inclusion` takes the `K`-point of the Weil restriction to `G(K)`.

In the coordinates `(u, x) = (u, v - t u σ(u))` the doubled root group `U_{2a}` is the subgroup
`u = 0` when `P.IsDoubleRootCentral` holds, and `(u, x) ↦ (0, x)` maps the product lattice of
KP Lemma C.4.2 to itself. This projection is not taken from the source, where no retraction is
used. The present module expresses it through the Heisenberg
normal form and verifies, assuming `Q.IsChart`, `Q.coords.IsDoubleRootCentral` and `r ≥ 0`
(`retraction_mem_filtration`), that it sends the block into `U_{2a,x,r}`. The fact that a point of the
block lying in `U_{2a}(K)` lies in `U_{2a,x,r}` uses axiom V4 of KP Definition 6.1.2
(`φ_{2a}(u) = 2 φ_a(u)` for `u ∈ U_{2a}(K)`), the field `double` of the Library's valuation
structure.

## Proof

- `mem_filtration_double_of_mem_filtrationBlock`: write the point as `u v` with
  `u ∈ U_{a,y,r}` and `v ∈ U_{2a,y,r}`. Then `u = g v⁻¹ ∈ U_{2a}(K)`, and by axiom V4 its value at
  `2a` is `2 φ_a(u) ≥ φ_a(u) ≥ r`, because `φ_a(u) ≥ r ≥ 0`.
- `mem_blockModel_integralPoints_iff` is the Library's description of the integral points of the
  restricted lattice model (`mem_integralPoints_canonicalWeilLatticeModel_iff`), stated for
  `blockModel` so that later steps need not unfold that abbreviation.
- `exists_central_mem_filtration`: the block characterization `blockModel_integralPoints_map`
  and `mem_blockModel_integralPoints_iff` put `p` in `X(E)_{r'} · Z(E)_s`. The Library's form of
  KP Lemma C.4.2 (`exists_fieldPoint_iff`, with `s ≤ 2r'` from `latticeDepth_mono`) writes `p` as
  the field point of `latticeData r' s` with integral coordinates `(α, β)`. Take `p₀` the field
  point with coordinates `(0, β)`. `second_fieldPoint`, applied to both field points, and the
  fact that the trace-one element of `latticeData r' s` is `traceOneMax` (by `rfl`) give
  `p₀.second = v - t u σ(u)`. The parameter `p₀` again has integral coordinates, so by
  `exists_fieldPoint_iff` and the block characterization its coordinate point lies in the
  block. It lies in `U_{2a}(K)` by `mem_rootGroupPoints_double_iff`, because `p₀.first = 0`,
  and the first statement concludes.
- `pointsEquiv_symm_eq` uses `MulEquiv.symm_trans_apply` for the composite of the section
  equivalence of the Weil restriction and the unitary parameter equivalence.
- `correctionForm` specifies `K` for both scalar roles of `LinearMap.compr₂` in composing the
  chart map `B` with the bilinear map `(y, y') ↦ t y σ(y')`.
- `quad_correctionCoeff` maps the standard basis of `K^d` back along `A⁻¹` using `Basis.map`.
  The coordinate expansion `u = Σ (A u)_s A⁻¹(δ_s)` follows from `Basis.sum_repr`.
  `UnitaryChartUpgrade.bilin_sum_smul` evaluates the bilinear form on this expansion.
- The parameter-point comparison transports `IsChart` along `pointsEquiv_symm_eq`, so `ψ`
  sends `Q.parameterPoint (u, v)` to `incl(B v + H(u, u)) · sec(A u)`.
  For `parameterPoint_comp_retraction`, compose this equality with the retraction and
  inclusion. The formula `chartPoint_comp_retraction_comp_inclusion'` then gives `incl`
  of the point of `Q.U₂` with vector coordinates `B v + H(u, u) + quad c (A u)`. Here
  `quad c (A u) = -(H(u, u) + B(t u σ(u)))` by `quad_correctionCoeff` and
  `correctionForm_apply`; linearity of `B` gives `B(v - t u σ(u))`.
- `parameterPoint_of_first_eq_zero`: by `IsChart` and `u = 0`, the chart point is
  `incl(B v) · sec(0)`, and `sec(0)` is the identity (`one_sec`).
- `map_parameterPoint_comp_jU` applies the field `comp_eq : ψ ≫ j_U = P.inclusion` of `Q`
  to a rational point using functoriality of the point map.
- `retraction_comp_eq` chains these equalities with `congrArg`, and `retraction_mem_filtration`
  combines it with `exists_central_mem_filtration`.
