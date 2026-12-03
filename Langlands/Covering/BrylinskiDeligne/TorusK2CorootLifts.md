# Coroot lifts in the bisector cover of split torus points

The module `Langlands.Covering.BrylinskiDeligne.TorusK2CorootLifts` computes,
in the cover of the points of the maximal torus of a split pinning by symbolic
Milnor `K₂`, the commutator of an arbitrary element with a lift of a coroot
value. For a bisector datum `(D, η)`, a simple coroot `α^∨` and a unit `a`,
it also constructs the element `({η(α^∨), a}, α^∨(a))` of the cover lying over
`α^∨(a)`, and proves its projection and product laws. This lift is a function
of the parameter `a`, not of the point `α^∨(a)`.

## Setting

Let `k` be a field (no hypothesis is placed on it), `p : SplitPinning G` a
split pinning of a group `G` over `k`, `T = p.torus` its maximal torus with
cocharacter lattice `Y`, and `Q : WeylInvariantQuadraticForm p` an integral
quadratic form on `Y` invariant under the Weyl group, with polarization
`B_Q(y, z) = Q(y + z) − Q(y) − Q(z)` (`polarization Q.form`). A root `α` is
given by an index `i : p.rootIndex`; then `α = p.rootDatum.root i` is a
character of `T`, `α^∨ = p.rootDatum.coroot i` is a cocharacter of `T`, and
`⟨α, y⟩ = p.rootDatum.root' i y`.

- `α(t) = p.charEval (p.rootDatum.root i) t ∈ kˣ` is the root character
  evaluated at a rational point `t ∈ T(k)`.
- `α^∨(a) = TorusSymbol.cocharacterPoint (p.rootDatum.coroot i) a ∈ T(k)` is
  the coroot evaluated at a unit `a ∈ kˣ`.
- `{a, b} = MilnorK2.symbol k a b ∈ K₂(k)` is the Milnor symbol, with
  `K₂(k) = MilnorK2 k`.

For a bisector `D` of `Q` (an integral bilinear form with `D(y, y) = Q(y)`),
the cover is `TorusK2Cover.groupExtension p.isSplitTorus D`, the extension
`K₂(k) → TorusK2Cover.Extension p.isSplitTorus D → T(k)` with inclusion `inl`
and projection `rightHom`, whose elements are pairs (coefficient `left`, point
`right`) multiplied with the cocycle `TorusK2Cover.cocycle`; on evaluated
cocharacters the cocycle is `(y(a), z(b)) ↦ {a, b}^{D(y, z)}`
(`TorusK2Cover.cocycle_cocharacterPoint`). For a bisector datum
`δ : BisectorDatum p Q`, the cover used is the one of its bisector
`δ.bisector`, and `η = δ.eta` is a homomorphism from the coroot lattice
`Y_sc` to `kˣ`.

## Declarations

### The polarization symbol at a coroot

`TorusK2Cover.symbol_polarization_coroot i a t`: the tensor symbol of `B_Q`
and the Milnor symbol at the pair `(t, α^∨(a))` is

`TorusSymbol.symbol p.isSplitTorus (polarization Q.form) (MilnorK2.symbol k).toPairing t (α^∨(a)) = {α(t), a}^{Q(α^∨)}`.

Proof. Both sides are homomorphisms of `t`: the left side by
`TorusSymbol.symbol_mul_left`, the right side as the composite of the
character `α`, the homomorphism `c ↦ {c, a}` and the power `Q(α^∨)`. The
evaluated cocharacters `y(b)` generate `T(k)`
(`TorusSymbol.closure_cocharacterPoint_eq_top`), so it suffices
(`MonoidHom.eq_of_eqOn_dense`) to compare the two sides at `t = y(b)`.

- The left side is `{b, a}^{B_Q(y, α^∨)}` (`TorusSymbol.symbol_cocharacterPoint`).
- Weyl invariance: by `isWeylInvariant_iff_coreflection`, `Q` is invariant
  under the reflection `y ↦ y − ⟨α, y⟩ α^∨`. Applying this invariance to the
  polarization gives the identity `B_Q(α^∨, y) = Q(α^∨) ⟨α, y⟩`
  (`Langlands.Covering.Dual.polarBilin_coroot`); with the symmetry
  `polarization_comm`, `B_Q(y, α^∨) = Q(α^∨) ⟨α, y⟩`.
- The root character on an evaluated cocharacter is
  `α(y(b)) = b^{⟨α, y⟩}`: `SplitPinning.charEval_torusCocharacterPoint` gives
  `b` raised to the lattice pairing of `α` and `y`, and the first component of
  `p.isRootDatum` identifies the pairing of the root datum with the lattice
  pairing.
- Hence the right side is `{b^{⟨α, y⟩}, a}^{Q(α^∨)} = {b, a}^{⟨α, y⟩ Q(α^∨)}`,
  using that the symbol is multiplicative in its first variable, which equals
  the left side.

### The commutator with a coroot lift

`TorusK2Cover.commutator_coroot_lift D i a t x z hx hz`: for any bisector `D`
of `Q`, any root `α` (not necessarily simple), any unit `a`, any point
`t ∈ T(k)`, any lift `x` of `t` (`hx : rightHom x = t`) and any lift `z` of
`α^∨(a)` (`hz : rightHom z = α^∨(a)`),

`x * z * x⁻¹ * z⁻¹ = inl ({α(t), a}^{Q(α^∨)})`.

Proof. `x z x⁻¹ z⁻¹` is Mathlib's commutator `⁅x, z⁆` (`commutatorElement_def`).
The commutator theorem for the cover,
`TorusK2Cover.torusK2CoverCommutator`, writes `⁅x, z⁆` as the image under
`inl` of the tensor symbol of `B_Q` at `(rightHom x, rightHom z) = (t, α^∨(a))`,
which `symbol_polarization_coroot` evaluates.

### The lifts of simple coroot values

For a bisector datum `δ = (D, η)`, a simple root (an index
`i : p.base.support`) and a unit `a`:

- `BisectorDatum.torusCorootLift δ i a` is the element of the cover of `D`
  with coefficient `{η(α^∨), a}` and point `α^∨(a)`. Here `η` is evaluated at
  the basis element `simpleCorootBasis p i` of `Y_sc`, whose image in `Y` is
  `p.rootDatum.coroot i` (`corootLatticeInclusion_simpleCorootBasis`). The
  lemmas `torusCorootLift_left` and `torusCorootLift_right` record the two
  coordinates. The definition takes the unit `a` as input, and the point
  `α^∨(a)` need not determine `a`. For split `PGL₂`, for example, `α^∨` is
  `a ↦ a²` in the ratio coordinate, so `α^∨(−1) = α^∨(1) = 1`. The lifts at
  `a = −1` and `a = 1` have coefficients `{η(α^∨), −1}` and `1`. Over `ℝ`
  with `η(α^∨) = −1` these differ, since the Hilbert symbol of `ℝ` sends
  `{−1, −1}` to `−1`.
- `rightHom_torusCorootLift` (the projection law):
  `rightHom (torusCorootLift δ i a) = α^∨(a)`.
- `torusCorootLift_eq_inl_mul_sectionMap`: the lift is
  `inl {η(α^∨), a} * s(α^∨(a))` for the distinguished section
  `s = TorusK2Cover.sectionMap p.isSplitTorus D`.
- `torusCorootLift_one`: the lift at `a = 1` is `1`.
- `torusCorootLift_mul` (the product law): for units `a`, `b`,

  `torusCorootLift δ i a * torusCorootLift δ i b = torusCorootLift δ i (a * b) * inl ({a, b}^{Q(α^∨)})`.

  Proof. The points agree because `α^∨` is a homomorphism. The coefficient of
  the product on the left is `{η(α^∨), a} {η(α^∨), b} c(α^∨(a), α^∨(b))`,
  since the action of `T(k)` on `K₂(k)` is trivial. The cocycle value is
  `{a, b}^{D(α^∨, α^∨)} = {a, b}^{Q(α^∨)}` (`cocycle_cocharacterPoint` and
  `Bisector.diagonal`), and `{η(α^∨), a} {η(α^∨), b} = {η(α^∨), ab}`
  (`SteinbergSymbol.map_mul_right`). On the right the coefficient is
  `{η(α^∨), ab} {a, b}^{Q(α^∨)} c(α^∨(ab), 1)`, and the cocycle is normalized
  (`NormalizedTwoCocycle.one_right`).
- `commutator_torusCorootLift`: for a lift `x` of `t ∈ T(k)`,
  `x * torusCorootLift δ i a * x⁻¹ * (torusCorootLift δ i a)⁻¹ = inl ({α(t), a}^{Q(α^∨)})`,
  the case `z = torusCorootLift δ i a` of `commutator_coroot_lift`.

The coefficient `{a, b}^{Q(α^∨)}` of the product law depends only on `Q`: the
bisector enters through `D(α^∨, α^∨) = Q(α^∨)`. The coefficient of the lift
itself depends on `η`.

## Sources

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
K₂*, Publ. Math. IHÉS 94 (2001), source
`brylinski-deligne-2001-central-extensions`.

- Corollary 3.14, printed p. 33 (one-based PDF p. 29): for `B = Σ bᵢⱼ xᵢ ⊗ xⱼ`
  the commutator of `K₂(k) → E(k) → T(k)` is
  `(t₁, t₂) ↦ Σ bᵢⱼ {xᵢ(t₁), xⱼ(t₂)}` (written additively in `K₂`). With
  `t₂ = α^∨(a)` one has `xⱼ(α^∨(a)) = a^{⟨xⱼ, α^∨⟩}`, so the commutator is
  `{χ(t₁), a}` for the character `χ = Σ bᵢⱼ ⟨xⱼ, α^∨⟩ xᵢ = B(·, α^∨)`, which is
  `Q(α^∨) α` by the identity above. This is `commutator_coroot_lift`. The proof
  of Proposition 3.13 on the same page writes the commutator as
  `c(t₁, t₂) − c(t₂, t₁)`, the convention `x z x⁻¹ z⁻¹` used here.
- (11.1.4)–(11.1.5), printed p. 73 (PDF p. 69): for a section `s[n]` of the
  extension over the torus `α^∨(G_m)` of a rank-one group,
  `s[n](h₁) s[n](h₂) = s[n](h₁ h₂) · c(h₁, h₂)` with
  `c(α^∨(a), α^∨(b)) = Q(α^∨){a, b}`. `torusCorootLift_mul` is the same product
  law, written multiplicatively, for the lifts `torusCorootLift δ i`. The
  module does not formalize the action of the adjoint torus of (11.1.6)–(11.1.7),
  printed p. 74 (PDF p. 70).

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), source
`gan-gao-2018-langlands-weissman-program`:

- §2.6, printed p. 201 (PDF p. 219): the cover of `T` for a bisector
  `D = Σᵢ x₁ⁱ ⊗ x₂ⁱ` has the group law
  `(t₁, 1)(t₂, 1) = (t₁ t₂, Πᵢ {x₁ⁱ(t₁), x₂ⁱ(t₂)})`, which is the cover
  `TorusK2Cover.Extension p.isSplitTorus D` used here.
- §§2.4–2.5, printed pp. 197–199 (PDF pp. 215–217): for a simple root `α`,
  let `T_sc` be the maximal torus of the simply connected cover `G_sc` of the
  derived group of `G`. Let `α^∨_sc` be the coroot of `α` as a cocharacter of
  `T_sc`; its image in `T` under the natural map `q : T_sc → T` is `α^∨`. The
  section `s_α` is defined on the rank-one torus `α^∨_sc(G_m)` of `T_sc`, with
  values in the cover of `T_sc`.
- Proposition 2.5, printed p. 201 (PDF p. 219): when the extension is
  incarnated by `(D, η)`, the image `q ∘ s_α` of this section in the cover of
  `T` sends the point `α^∨_sc(a)` to the pair with point `α^∨(a)` and
  coefficient `{η(α^∨), a}`. The proof writes it as a function of `a`. In the
  coefficient-first order of the Lean cover, `α^∨_sc(a)` maps to
  `({η(α^∨), a}, α^∨(a))`. `torusCorootLift δ i a` takes this formula, as a
  function of the unit `a`, as its definition. This matches the source
  because `α^∨_sc` is a basis vector of the cocharacter lattice `Y_sc` of
  `T_sc`, so the cocharacter `α^∨_sc` is injective and the point `α^∨_sc(a)`
  determines `a`. The ambient point `α^∨(a)` alone does not determine the
  pair, as the `PGL₂` example above shows. The module does not
  construct `G_sc`, its cover or the section `s_α`, and it does not prove that
  `torusCorootLift` is the image of `s_α`.
