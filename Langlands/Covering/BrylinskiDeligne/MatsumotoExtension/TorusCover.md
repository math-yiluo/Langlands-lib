# Central extensions of the torus with Weyl operators

The module `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.TorusCover` defines the
input of the construction of Matsumoto, *Sur les sous-groupes arithmétiques des groupes
semi-simples déployés*, §§6–7 (printed pp. 33–47). This input is a central extension of the
rational points of the split torus, together with Weyl operators. Matsumoto constructs such
extensions in §6. The structure below records exactly the properties that the construction
of the extension from printed p. 40 on uses (Lemma 6.5, printed p. 38; Lemma 6.7, printed
p. 40; the torus part of Lemma 7.2(b), printed p. 45).

## The structure

Let `P` be a finite reduced root datum with character lattice `X`, `b` a base, `K` a field and
`A` a commutative group. The torus points are the characters `Multiplicative X →* Kˣ`.
`rootValue P i χ` is the value `χ(α_i)` of such a character at a root. Its values at the
coroot characters are `rootValue_corootChar` (`u^{⟨α_i, α_j^∨⟩}`) and
`rootValue_corootChar_self` (`u²`). A `TorusCover b K A` consists of:

- a group `H`, an injective central inclusion `incl : A →* H` and a surjective projection
  `proj : H →* (Multiplicative X →* Kˣ)` with kernel `incl.range`;
- for each simple root `i`, lifts `lift i u` of the coroot elements `h_i(u)` and a Steinberg
  cocycle `cocycle i`, with `lift i u * lift i v = incl (cocycle i u v) * lift i (u v)`;
- the commutation rule `lift_comm`:
  `z h̃_i(v) z⁻¹ = h̃_i(m⁻¹)⁻¹ h̃_i(v m⁻¹)` with `m = rootValue i (proj z)`;
- automorphisms `refl i` of `H` with `refl i z = h̃_i(m⁻¹) z`, `m = rootValue i (proj z)`
  (`refl_apply`). They are written `θ_i` below. On a lift,
  `θ_i(h̃_j(u)) = h̃_i(u^{-⟨α_i, α_j^∨⟩}) h̃_j(u)`, with the correction factor on the left. They
  play the role of the inverses of Matsumoto's operators; see the comparison below;
- the braid relations `braid` among the `θ_i`. Evaluating reduced words then gives `θ_σ` for
  every Weyl element (`theta`, via `braidSection` of
  `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.WeylPerm`);
- the torus part of Lemma 7.2(b), `braidSection_lift`: `θ_σ(h̃_β(u)) = h̃_α(u)` whenever
  `σ β = α` for simple roots `α, β`. Matsumoto's Lemma 7.2(b) states, for `σ β = α`, the Weyl
  identity `σ s_β = s_α σ`, the root-group identity `w(σ) x_β(v) w(σ)⁻¹ = x_α(v)` and the
  torus identity `w̃(σ) h̃_β(t) w̃(σ)⁻¹ = h̃_α(t)`, within the rank-two types of §7. Only the
  torus identity is an axiom here, required for every Weyl element and stated for `θ_σ`. The
  Weyl identity holds for all Weyl permutations (`IsWeylLike.conj` of `WeylPerm`), and the
  root-group identity is `nsec_conj_of_eq` of `MatrixTits`.

## Derived identities

- `lift_one`, `proj_incl`, `incl_mem_center`, `lift_inv`: elementary consequences of the
  axioms.
- `refl_incl` and `theta_incl`: the operators fix `A`.
- `proj_refl` and `rootValue_proj_refl`: `θ_i` covers the reflection `s_i` of the torus, so
  `α_i(θ_i z) = α_i(z)⁻¹`.
- `refl_lift_self`: `θ_i(h̃_i(u)) = h̃_i(u⁻¹)`. It uses `c((u²)⁻¹, u) = 1`
  (`cocycle_inv_sq_self` of `RankOneLift`).
- `mul_lift`, `lift_mul_mul_lift`, `refl_mul_lift`: rewritings of the commutation rule.
  For example `θ_i(z) h̃_i(v) = h̃_i(v α_i(z)⁻¹) z`.
- `refl_refl`: `θ_i² = Ad(h̃_i(-1))`. This is the analogue for `refl` of Matsumoto's
  Lemma 6.5(c), `θ_α² = θ_α⁻² = Ad(h̃_α(-1))`. The proof applies
  `refl_apply` twice and evaluates the resulting product of lifts in the coordinates
  `liftCoord` of `RankOneLift`, using `SteinbergCocycle.neg_mul_right` and the inversion law.
- `theta_one`, `theta_simple_mul`, `theta_mul_simple`: the braid section is multiplicative
  along reduced products.
- `theta_lift` restates `braidSection_lift`. `theta_lift_opp` treats the case `σ β = -α`:
  then `θ_σ(h̃_β(u)) = h̃_α(u⁻¹)`. The proof writes `σ = τ s_β` with `τ β = α`, so that
  `θ_σ = θ_τ θ_β`, and applies `refl_lift_self` and `braidSection_lift`.

## Comparison with Matsumoto's operators

Matsumoto's Lemma 6.5(a), printed p. 38, gives automorphisms `θ_α` of his torus extension `H̃`
fixing `A`, determined by `θ_α⁻¹(h̃_β(t)) = h̃_β(t) h̃_α(t^{-⟨α, β^∨⟩})` (he writes the exponent
`-αβ*`). His Lemma 6.7(d), printed p. 40, reads `λ_α⁻¹ λ(h̃) λ_α = λ(w̃_α(1) h̃ w̃_α(1)⁻¹)`, and
conjugation by `w̃_α(1)` on `H̃` is `θ_α⁻¹`: in the group `N*` of printed p. 39,
`w̃_α h̃ w̃_α⁻¹ = θ_α(h̃)`, and `w̃_α(1)` is the image of `w̃_α⁻¹` (Lemma 6.6). Here `λ_α⁻¹`
covers left multiplication by `w_α(1)`.

The field `refl` plays the role of `θ_α⁻¹`. The left Weyl operator of `CoverSpace` covers left
multiplication by `w_α(1)`, and `TorusOperators.lamWFun_lamTFun` shows that conjugation by it
acts on the torus operators through `refl`. The product order differs, however. `refl` puts
the factor `h̃_α(m⁻¹)`, `m = α(z̄)`, on the left of `z`, and Matsumoto's formula puts it on the
right of `h̃_β(t)`. In a `TorusCover` the commutation rule gives
`z h̃_α(m⁻¹) = incl(c_α(m, m))⁻¹ h̃_α(m⁻¹) z`, using `c_α(m⁻¹, m⁻¹) = c_α(m, m)`. So the
right-hand formula differs from `refl` by a central factor, which need not be trivial. For
adjacent simple roots `α, β` of type `A₂`, `t = -1` and the real sign symbol (value `-1` on pairs
of negative units, `1` otherwise), `m = -1` and `c_α(-1, -1) = -1`. The construction does not use
Matsumoto's `θ_α`. Every property of `refl` that it needs is a field of the structure or is
proved below for `refl` itself.
