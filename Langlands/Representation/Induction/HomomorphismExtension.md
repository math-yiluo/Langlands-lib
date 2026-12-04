# Extension of induced functions along a homomorphism with one double coset

Setting: `R` is a commutative ring, `G` and `L` are topological groups, `P ≤ G` and
`Q ≤ L` are subgroups, `σ` is a representation of `P` on `V` and `τ` a representation of
`Q` on `W`, both over `R`. A group homomorphism `ι : L →* G` satisfies `ι⁻¹(P) = Q`
(hypotheses `hQ : Q ≤ P.comap ι` and `hP : P.comap ι ≤ Q`). A linear map `h : W → V` is
compatible with `ι` (`hh`: `h (τ q w) = σ (ι q) (h w)` for `q ∈ Q`).

The induced spaces are the Library's unnormalized smooth inductions `smoothInduced`
(`Langlands.Representation.Induction.Definitions`): functions `φ` with
`φ(q g) = τ(q) φ(g)` that are right invariant under some open subgroup.

## Declarations

- `homExtension_value_eq`: if `p ι(g) = p' ι(g')` with `p, p' ∈ P`, then
  `σ(p) h(φ(g)) = σ(p') h(φ(g'))` for every `Q`-equivariant `φ`. Indeed
  `ι(g' g⁻¹) = p'⁻¹ p ∈ P`, so `g' g⁻¹ ∈ Q`, and equivariance of `φ` and compatibility of
  `h` move the factor across.
- `homExtensionValue`: assuming `G = P · ι(L)` (hypothesis `hfactor`: every `x` is
  `p * ι g`), the function `x = p ι(g) ↦ σ(p) h(φ(g))`, defined through a chosen
  factorization. `homExtensionValue_mul` evaluates it at any factorization.
- `homExtension`: the extension of a smooth induced function on `L` to a smooth induced
  function on `G`. It assumes the smoothness hypothesis `hsmooth`: for every open subgroup
  `K` of `L` there is an open subgroup `O` of `G` each of whose elements factors as
  `ι(k) c` with `k ∈ K` and `c ∈ P`, where `c` commutes with `ι(L)` and `σ(c)` fixes the
  image of `h`. Right translation by such an element changes `p ι(g)` into
  `(p c) ι(g k)`, which leaves the value unchanged when `φ` is right `K`-invariant.
- `eval_homExtension_mul`, `eval_homExtension`: the extension takes the value
  `σ(p) h(φ(g))` at `p ι(g)`, and `h(φ(g))` at `ι(g)`.
- `homExtensionIntertwining`: the extension as an intertwiner from
  `smoothInduced Q τ` to the restriction along `ι` of `smoothInduced P σ`.
  Additivity, homogeneity and equivariance are checked at `p ι(g)`.
- `homExtension_injective`: if `h` is injective then so is the extension, since its
  value at `ι(g)` is `h(φ(g))`.
- `homExtension_smooth_of_presentation`: a sufficient condition for `hsmooth`. Let `T`
  be a topological group with an open homomorphism `π : T →* G`, a continuous
  homomorphism `α : T →* L` and a homomorphism `β : T →* P` with
  `π(y) = ι(α y) · β(y)`, where each `β(y)` commutes with `ι(L)`. Suppose that on an
  open subgroup `O'` of `T`, `σ(β y)` fixes the image of `h`. Then `hsmooth` holds: for
  `K` open in `L`, take `O = π(O' ∩ α⁻¹(K))`.

## Origin

This is the elementary half of Mackey's restriction formula for a single double coset
`P \ G / ι(L)`: a map of inducing data along `ι` yields a map of induced
representations. The smoothness criterion is the form needed for covers of Levi
subgroups of `GL_n`, where the relevant `T` is a determinant-power subgroup presented as
a central product of block covers.
