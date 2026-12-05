# The lift of the Steinberg group to Matsumoto's extension

The module `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.SteinbergLift` determines
the values of a lift of the Steinberg group to the left group `L` of the construction (module
`Extension`) on the generators of a simple root. It then computes the Steinberg cocycle of the lift at that root. This is the
last step of Matsumoto's argument (*Sur les sous-groupes arithmétiques des groupes
semi-simples déployés*: the rank-one computation at the end of §7, printed p. 47, with
Lemma 6.10(a), printed p. 42, and the conclusion of §6, printed p. 43), carried out here for
any Chevalley model and any torus cover.

## The matrix projection

For `D : ChevalleyLieData P b` and a Chevalley model `M : D.toChevalleyData.ChevGroup k`:

- `chevPointMatrix D M` is the matrix evaluation `rationalPoints M.H →* GL_n(k)` of the
  rational points of the model. It is injective (`chevPointMatrix_injective`) and sends the
  Steinberg point `M.steinbergX i t` to `x_i(ε_i t)` (`chevPointMatrix_steinbergX`), where
  `ε_i` is the sign `D.toChevalleyData.steinbergSign i`.
- `StGroup D k` is the Steinberg group `SteinbergGroup k (chevalleySteinbergData D .atLeastTwo)`
  of the Library.
- `stMatrixProj D M` is `chevPointMatrix` composed with the Library's
  `chevalleySteinbergProjection`. It sends the generator of a simple root to `x_α(t)` and the
  generator of its opposite to `x_{-α}(t)` (`stMatrixProj_simple`,
  `stMatrixProj_opposite_simple`), because the signs are trivial there.
- `torusCharAut D χ` is the action of a torus point `χ` on the Steinberg group,
  `x_j(t) ↦ x_j(χ(α_j) t)`. It is the Library's `SteinbergGroup.characterAction` for the
  labelled character attached to `χ`. `stMatrixProj_torusCharAut` shows that the projection
  intertwines it with conjugation by `D.torusHom χ`.

## Lifts and their values

`Sset.IsLift f` says that `f : StGroup D k →* L` lifts the projection
(`extProj (f g) = stMatrixProj D M g`) and is the only homomorphism doing so. This holds for
the homomorphism given by the universal property of a universal central extension.

- `IsLift.map_torusCharAut`: `f (χ · g) = λ(z) f(g) λ(z)⁻¹` when `χ` is the image of `z`.
  Both sides are lifts, so they agree by uniqueness.
- `IsLift.map_simple`: `f(x_α(t)) = λ(x_α(t))`. The two sides differ by a coefficient
  `κ(t) ∈ A`, since both cover `x_α(t)`. The map `κ` is additive, by the additivity of the
  generators and of `x̃_α`. It is invariant under scaling by `s²`: conjugating by `λ(h̃_α(s))`
  scales `x̃_α` by `α(h_α(s)) = s²`, and `map_torusCharAut` applies on the Steinberg side.
  Choosing `s` with `s² ≠ 1`, `additive_trivial_of_scale` shows that an additive map
  invariant under scaling by `r ≠ 1` is trivial: `κ((r - 1) t) = κ(r t) κ(t)⁻¹ = 1`.
- `IsLift.map_opp_simple`: `f(x_{-α}(t)) = λ_α λ(x_α(-t)) λ_α⁻¹ = yL α t`. The argument is the
  same. `yL` is additive (`yL_add`), lies in `L` (`yL_mem_leftGroup`), and is scaled by
  `α(z)⁻¹` under conjugation by `λ(z)` (`lamT_mul_yL`).
- `IsLift.map_weylWord` and `IsLift.map_torusWord`: the lift sends the Weyl and torus words of
  the Steinberg group to the lifted words of `Defect`.
- `IsLift.map_torusDefect`: for units `a` and `c`,
  `f(torusDefect α a c) = extIncl (c_α(c, a)⁻¹)`, by `torusDefectL_eq`.

The auxiliary lemmas are `coe_extIncl`, `extProj_eq_of_cover` (the covered translation can be
read off at any point) and `exists_extIncl_of_extProj_eq_one` (an element covering the
identity is a coefficient).
