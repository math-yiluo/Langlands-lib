# Genuine automorphic forms on a topological cover of the adelic general linear group

The module `Langlands.Covering.GenuineAutomorphicForms` defines automorphic forms on a
topological group `E` that maps to `GL_r(𝔸_K)`, for a number field `K`, through a group
homomorphism `p : E →* AdelicGL K r`. It is written for the adelic metaplectic covers of
`GL_r`, such as the Kazhdan–Patterson covers, where `E` is a central extension of
`GL_r(𝔸_K)` by a finite group of roots of unity, but the definitions only use the group, its
topology and `p`. Genuineness is imposed through an arbitrary homomorphism `ι : A →* E` and a
character `ε : A →* ℂˣ`, and automorphy through an arbitrary homomorphism
`s : RationalGL K r →* E` lifting the rational points.

All declarations are in the namespace `Langlands.Covering.GenuineAutomorphic`.

## Archimedean derivatives without a Lie structure on the cover

The cover `E` carries no manifold structure here. Derivatives in the archimedean directions are
taken through *slices*: functions on the archimedean group `GL_r(K_∞) = InfiniteAdelicGL K r`
that describe `φ` near a point.

- `IsArchimedeanSlice p φ e h` says that for every `y` in some neighbourhood of `1` in `E` and
  every archimedean element `x` with `p y = AdelicGL.ofInfinite K r x`, one has
  `φ (e * y) = h x`. No local section of `p` is chosen: the condition is imposed on every `y`
  near `1` over the archimedean element `x`.
- `IsArchimedeanSmooth p φ` says that `φ` has, at every point, a slice lying in
  `ArchimedeanGL.SmoothFunctions K r`, the real-smooth complex functions on `GL_r(K_∞)`.
- `envelopingDerivative p D φ e`, for `D` in the complexified universal enveloping algebra
  `ArchimedeanGL.EnvelopingAlgebra K r`, is the value at the identity of
  `ArchimedeanGL.envelopingAction K r D h` for a smooth slice `h` of `φ` at `e`, chosen by
  choice; it is defined to be `0` when `φ` has no smooth slice at `e`.

When `p` is an open map, the slice is determined near the identity:
`IsArchimedeanSlice.eventuallyEq` proves that two slices of `φ` at `e` agree on a
neighbourhood of `1`. `envelopingAction_apply_eq_of_eventuallyEq` shows, from the Library
theorem `ArchimedeanGL.envelopingSupport` (enveloping operators do not enlarge topological
supports), that the value of `envelopingAction K r D f` at a point depends only on the germ of
`f` there. Together they give `envelopingDerivative_eq_of_slice`: with `hp : IsOpenMap p`, the
derivative is computed by *any* smooth slice. `envelopingDerivative_add`,
`envelopingDerivative_smul` and `envelopingDerivative_zero` give linearity on archimedean-smooth
functions.

The slice derivative is the usual right-regular derivative on the cover. The enveloping action
on `GL_r(K_∞)` is the right-regular one: a real Lie algebra element `X` acts by
`f ↦ d/dt f (g exp(tX))` at `t = 0`, and a product of generators by iterated derivatives of
`f (exp(t₁X₁) ⋯ exp(tₖXₖ))`. If `t ↦ ỹ(t)` are continuous one-parameter lifts to `E` of these
archimedean one-parameter subgroups, then for small parameters the products of the lifts lie near
`1` in `E` over the products of the archimedean elements, and the slice condition gives
`φ (e * ỹ₁(t₁) ⋯ ỹₖ(tₖ)) = h (exp(t₁X₁) ⋯ exp(tₖXₖ))`. Because the slice condition is
imposed on all `y` near `1`, not along a chosen local section, no multiplicativity of a section
is needed. The module does not formalize one-parameter lifts; this comparison explains the
definition and is not a theorem of the module.

The two openness facts used are that `p` is an open map and that `AdelicGL.ofInfinite K r` is
continuous. Neither a continuous section of `p` nor discreteness of its kernel is assumed in this
module; a cover that is a local homeomorphism, for instance a covering map, is an open map.

## Conditions on functions

For `φ : E → ℂ`:

- Right translation is the Library's representation `Whittaker.rightTranslation ℂ E` of `E` on
  `E → ℂ` (module `Langlands.Representation.Whittaker.Algebraic`), given by
  `(Whittaker.rightTranslation ℂ E g φ) e = φ (e * g)`.
- `IsCenterFinite p φ`: the enveloping derivatives of `φ` by the elements of the centre
  `ArchimedeanGL.EnvelopingCenter K r` (through `ArchimedeanGL.centerInclusion K r`) span a
  finite-dimensional space.
- `infiniteCompactPreimage p` is the preimage under `p` of the image in `GL_r(𝔸_K)` of
  `standardInfiniteCompact K r`, the product of the orthogonal groups at real places and the
  unitary groups at complex places. `IsInfiniteCompactFinite p φ` says that `φ` is a finite
  vector (`FiniteVectors.IsFiniteVector`) for right translation by this preimage.
- `HasFiniteLevel p φ`: there is a neighbourhood `U` of `1` in `E` such that every `y ∈ U` whose
  image `p y` has trivial archimedean component (`AdelicGL.infinite K r (p y) = 1`) satisfies
  `φ (e * y) = φ e` for all `e`. For a cover that splits continuously over a small open compact
  subgroup `L` of `GL_r(𝔸_{K,f})` and has discrete kernel, this is right invariance under the
  image of some such `L`, which is the finite-level condition of the sources; this module does
  not prove that comparison.
- `HasModerateGrowth p φ`: `‖φ e‖ ≤ C · ‖p e‖ ^ d` for some `C ≥ 0` and `d`, where `‖g‖` is the
  adelic matrix height `AdelicMatrixHeight.height K r g`: the product over the archimedean places
  of `r` times the local maximum of the entries of `g` and `g⁻¹`, raised to the local degree,
  times the product over the finite places of the local maxima of the entries of `g` and `g⁻¹`.
  By `AdelicMatrixHeight.height_eq_scalar_mul_sourceNorm` this is a fixed constant (`r` raised
  to the sum of the local degrees of the archimedean places) times Cogdell's adelic norm, the
  product over all places of the local maxima. It is not the supremum over places used by
  Borel and Jacquet; see "Two conventions for the growth norm" below.
- `HasUniformModerateGrowth p φ`: one exponent `d` such that for every `D` there is `C ≥ 0`
  with `‖envelopingDerivative p D φ e‖ ≤ C · ‖p e‖ ^ d`.
- `IsGenuine ι ε φ`: `φ (ι a * e) = ε a · φ e` for all `a` and `e`.
- `IsRationalInvariant s φ`: `φ (s γ * e) = φ e` for every rational point `γ ∈ GL_r(K)`.

`IsGenuineAutomorphicForm p ι ε s φ` is the conjunction of continuity, `IsGenuine`,
`IsRationalInvariant`, `HasFiniteLevel`, `IsArchimedeanSmooth`, `IsInfiniteCompactFinite`,
`IsCenterFinite` and `HasModerateGrowth`: the `K`-finite automorphic forms of Cogdell's
Definition 2.2, with his product norm, transported to the cover. The conditions other than growth
are those of Borel–Jacquet §4.2(a)–(c), stated through finiteness under the archimedean compact
subgroup and finite level instead of an idempotent; the growth condition differs from
Borel–Jacquet's, as explained below. `IsSmoothGenuineAutomorphicForm p ι ε s φ`
drops the finiteness under the archimedean compact subgroup and replaces moderate growth by
uniform moderate growth: the smooth automorphic forms of Cogdell's Definition 2.3, which are the
automorphic forms used by Takeda for the covers of `GL_r`.

## Closure and the spaces of forms

Each condition holds for `0` and is preserved by sums and scalar multiples:
`IsArchimedeanSlice.add`, `IsArchimedeanSlice.smul`, `isArchimedeanSlice_zero`,
`IsArchimedeanSmooth.add`, `IsArchimedeanSmooth.smul`, `isArchimedeanSmooth_zero`,
`IsCenterFinite.add`, `IsCenterFinite.smul`, `isCenterFinite_zero`,
`IsInfiniteCompactFinite.add`, `IsInfiniteCompactFinite.smul`, `isInfiniteCompactFinite_zero`,
`HasFiniteLevel.add`, `HasFiniteLevel.smul`, `hasFiniteLevel_zero`,
`HasModerateGrowth.add`, `HasModerateGrowth.smul`, `hasModerateGrowth_zero`,
`HasUniformModerateGrowth.add`, `HasUniformModerateGrowth.smul`,
`hasUniformModerateGrowth_zero`, `IsGenuine.add`, `IsGenuine.smul`, `isGenuine_zero`,
`IsRationalInvariant.add`, `IsRationalInvariant.smul` and `isRationalInvariant_zero`.
The closure lemmas for centre finiteness and uniform growth use `IsOpenMap p` and archimedean
smoothness, through the linearity of `envelopingDerivative`. The growth lemmas for sums use
`0 < r`: then `AdelicMatrixHeight.one_le_height` gives `1 ≤ ‖p e‖`, so a bound with a smaller
exponent implies the bound with the larger one.

With `hr : 0 < r` and `hp : IsOpenMap p`:

- `genuineAutomorphicForms p ι ε s hr hp` is the complex subspace of `E → ℂ` of genuine
  automorphic forms (`mem_genuineAutomorphicForms`);
- `smoothGenuineAutomorphicForms p ι ε s hr hp` is the subspace of smooth genuine automorphic
  forms (`mem_smoothGenuineAutomorphicForms`);
- `IsAutomorphicSubrepresentation p ι ε s hr hp V` says that a subspace `V` lies in
  `smoothGenuineAutomorphicForms p ι ε s hr hp` and is stable under right translation by every
  element of `E`.

The module does not prove that the space of smooth genuine automorphic forms is itself stable
under right translation, and it does not compare these spaces with the forms on the matrix group
in `Langlands.Automorphic.IsAutomorphicForm` when `p` is the identity.

## Sources and provenance

The conditions follow the adelic definitions of automorphic forms:

- A. Borel and H. Jacquet, “Automorphic forms and automorphic representations,” in *Automorphic
  Forms, Representations and L-Functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979),
  pp. 189–202: §4.1 (smooth functions on the adelic group: continuous, smooth in the
  archimedean variable and locally constant in the finite adelic variable; printed p. 194, PDF
  p. 189), §4.2 (the definition: left invariance under the rational points; invariance under
  convolution by an idempotent attached to a finite set of types of the archimedean maximal
  compact subgroup and to an open compact subgroup of the finite adelic group; annihilation by an
  ideal of finite codimension in the centre of the enveloping algebra; slow increase of
  `x ↦ f (x · y)` on the archimedean group for each fixed finite adele `y`; printed
  pp. 194–195, PDF pp. 189–190) and §4.3, formula (4) (an adelic norm defined as a supremum over
  places; printed p. 195, PDF p. 190; see the next section). Registered source
  `borel-jacquet-1979-automorphic`.
- J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL_n*, Fields
  Institute lectures (2003), Lecture 2: the adelic norm as a product over places (printed p. 16,
  PDF p. 20), Definition 2.2 (`K`-finite automorphic forms, printed p. 17, PDF p. 21) and
  Definition 2.3 (smooth automorphic forms, with uniform moderate growth, printed p. 18, PDF
  p. 22). Registered source `cogdell-2003-fields-lectures-www`.
- S. Takeda, “Remarks on metaplectic tensor products for covers of GL_r,” Pacific J. Math. 290
  (2017), 199–230, §2, p. 204 (PDF p. 7): automorphic forms on the covers of `GL_r(𝔸)` are taken
  to be smooth automorphic forms in Cogdell's sense, and a form is genuine when it transforms
  by the embedding of the roots of unity into `ℂˣ`. Registered source
  `takeda-2017-remarks-metaplectic-tensor-products`.
- D. A. Kazhdan and S. J. Patterson, “Metaplectic forms,” Publ. Math. IHÉS 59 (1984), 35–142,
  Introduction, p. 36 (PDF p. 3): metaplectic forms are automorphic forms on the covering group.
  Registered source `kazhdan-patterson-1984-metaplectic-forms`.

## Two conventions for the growth norm

The two sources measure growth with different adelic norms on `GL_r(𝔸_K)`:

- Borel–Jacquet §4.3, formula (4), printed p. 195: `‖g‖ = sup_v max_{i,j}(|g_{ij}|_v, |(g⁻¹)_{ij}|_v)`,
  a supremum over all places. They state that, for continuous functions satisfying §4.2(a) and
  (b), a bound `|f| ≤ C ‖g‖^d` is equivalent to §4.2(d).
- Cogdell, printed p. 16: `‖g‖ = ∏_v max_{i,j}(|g_{ij}|_v, |(g⁻¹)_{ij}|_v)`, a product over all
  places.

The module follows the later source, Cogdell: `HasModerateGrowth` and `HasUniformModerateGrowth`
use `AdelicMatrixHeight.height`, which is Cogdell's product norm up to the fixed constant
factor recorded above.

The equivalence printed after Borel–Jacquet's formula (4) fails for the supremum norm. Take
`r = 1`, `K = ℚ` and `f(a) = ∏_v |a_v|_v` on the ideles. By the product formula `f` is invariant
under `ℚ^×`; it is fixed by `{±1}` at the real place and by `∏_p ℤ_p^×`, and the Euler operator
`a d/da` acts on it as the identity, so it satisfies §4.2(a)–(c). For a fixed finite part it is
`|x|` times a constant on `ℝ^×`, so it satisfies §4.2(d), and `f(a) ≤ ∏_v max(|a_v|_v, |a_v⁻¹|_v)`
bounds it by the product norm. Given an exponent `d`, choose `m > d` distinct primes
`p_1, …, p_m`; for `T > 1` let `a` have `p_i`-component `p_i^{-k_i}` with
`k_i = ⌊log_{p_i} T⌋` and all other components `1`. The supremum norm of `a` is at most `T`,
while `f(a) = ∏_i p_i^{k_i} ≥ T^m / (p_1 ⋯ p_m)`. Since `m > d`, for every `C` the bound
`f(a) ≤ C ‖a‖^d` fails once `T` is large, so `f` does not grow moderately for the supremum norm
although it satisfies §4.2(d). The module does not compare
its growth conditions with the place-by-place condition §4.2(d).

## Scope of the derived formulation

The sources work with groups that are Lie groups at the archimedean places. The slice
formulation, the choice-based `envelopingDerivative` with its uniqueness theorem, the
neighbourhood form of finite level and the general coefficient data `ι`, `ε`, `s` are derived
here so that the definitions apply to an arbitrary topological group over `GL_r(𝔸_K)`.
