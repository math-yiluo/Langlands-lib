# The torus defect in Matsumoto's extension

The module `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.Defect` computes, in the
left group `L` of Matsumoto's set, the torus defect of the lifted Steinberg words of a simple
root. It shows that the Steinberg cocycle read off from the extension is the cocycle of the
torus cover, transposed and inverted. Matsumoto determines the Steinberg cocycle of his
extension in rank one at the end of §7 (*Sur les sous-groupes arithmétiques des groupes
semi-simples déployés*, printed p. 47, PDF p. 48), and passes to a simple root of a group of
any rank through Lemma 6.10(a) (printed p. 42).

## Lifted words

For a simple root `α`, write:

- `xL D T α s = λ(x_α(s))`, the lift of a root element;
- `yL D T hspan α s = λ_α λ(x_α(-s)) λ_α⁻¹`, a lift of `x_{-α}(s)`;
- `weylWordL α a = x̃_α(a) ỹ_α(-a⁻¹) x̃_α(a)`, the lifted Weyl word `w̃_α(a)`;
- `torusWordL α a = w̃_α(a) w̃_α(-1)`, the lifted torus word `h̃_α(a)`.

These are the words `SteinbergGroup.weylWord` and `SteinbergGroup.torusWord` of the Library's
presentation of the Steinberg group, evaluated at the lifts.

## Computation

The relations of `TorusOperators` are used in the following forms:

- `xL_add`, `xL_zero`, `xL_mul_xL_neg`, `xL_neg_mul_xL`: `x̃_α` is additive.
- `lamW_mul_lamT`: `λ_α λ(z) = λ(θ_α z) λ_α`.
- `lamT_mul_xL`: `λ(z) x̃_α(s) = x̃_α(α(z) s) λ(z)`.
- `lamT_inv`: `λ(z)⁻¹ = λ(z⁻¹)`.
- `rootValue_proj_tl_inv`: `h̃_α(-1)` has root value `1`.

`weylWordL_eq` proves `w̃_α(a) = λ(h̃_α(-a) h̃_α(-1)⁻¹) λ_α`. The proof inserts the rank-one
relation `lamW_lamU_lamW` at `t = a⁻¹` and `λ_α² = λ(h̃_α(-1))` into the definition of the
Weyl word. The resulting factors `x̃_α(±a)` cancel, because `h̃_α(-1)⁻¹` commutes with `x̃_α`.
`torusWordL_eq` deduces `h̃_α(a) = λ(h̃_α(-a) h̃_α(-1)⁻¹)`.

`torusDefectL_eq` is the main result. For units `a` and `c`,

`h̃_α(a) h̃_α(c) h̃_α(ac)⁻¹ = smulPerm (c_α(c, a)⁻¹)`,

where `c_α = T.cocycle α`. The three torus words are `λ` of explicit products of lifts. Writing
`h̃(-u) h̃(-1)⁻¹ = incl(c_α(u,-1))⁻¹ h̃(u)` and multiplying in the coordinates `liftCoord` of
`RankOneLift` reduces the defect to a coefficient. That coefficient is `c_α(c,a)⁻¹` by
`cocycle_defect_identity`: `c(a,b) c(ab,-1) c(b,a) = c(a,-1) c(b,-1)`.
