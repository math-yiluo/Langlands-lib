# The bilinear torus cover of a Steinberg symbol

The module `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.BilinearModel` constructs,
for a Steinberg symbol `s : SteinbergSymbol K A` and a symmetrizer `Q` of the Cartan matrix, a
torus cover (`TorusCover`) whose Steinberg cocycle at a simple root `a` is `s^{Q_a}`
(`bilinCover_cocycle`). When `Q` is normalized by `Q_a = 1` at the long simple roots, as in the
final non-symplectic case of the existence theorem, the cocycle at the long simple roots is
`s`. This is the input of Matsumoto's construction outside symplectic type.

Matsumoto (*Sur les sous-groupes arithmétiques des groupes semi-simples déployés*, §6, printed
pp. 37–38, PDF pp. 38–39) builds the cover for simply laced root systems from a total order on
the simple roots, with the Weyl operators of Lemma 6.5 (printed p. 38). He obtains the types
`B_n`, `F_4` and `G_2` by folding (Lemma 6.4, printed p. 37). This module instead treats all
non-symplectic types at once, with a symmetrizer `Q` of the Cartan matrix in the cocycle.

## Symbols

`symbolLeft` and `symbolRight` view the symbol as a homomorphism in either argument, which
gives the laws for `1`, integer powers and inverses (`symbol_one_left`, `symbol_zpow_left`,
`symbol_inv_left`, and their right versions). From `s(u, -u) = 1`
(`Langlands.KTheory.SteinbergSymbol.neg_self` of the Library):

- `symbol_self`: `s(u, u) = s(u, -1)`;
- `symbol_neg_one_zpow_two`: `s(u, -1)^{2n} = 1`;
- `symbol_pow_pow`: `s(u^p, u^q) = s(u, -1)^{pq}`.

`symbolPowCocycle s n` is the Steinberg cocycle `(u, v) ↦ s(u, v)^n`. It satisfies the
cocycle law by bimultiplicativity, the inversion law, and the Steinberg relation because
`s(a, 1 - a) = 1`.

## The cover

Let `Q : Δ → ℤ` and `D : Δ → Δ → ℤ` satisfy `D_{da} + D_{ad} = Q_a ⟨α_a, α_d^∨⟩` (`hD`). Then
`Q` is a symmetrizer, and `D_{aa} = Q_a` (`diag_eq`).

- `bilinVal s D t t' = ∏_{d,e} s(t_d, t'_e)^{D_{de}}` is bimultiplicative
  (`bilinVal_mul_left`, `bilinVal_mul_right`). `bilinCocycle s D` is the corresponding cocycle
  on simple-coroot coordinates. `bilinVal_mulSingle_left` and `bilinVal_mulSingle_right`
  evaluate it on coordinate vectors.
- `bilinLift a u = (s(u, -1)^{Q_a}, h_a(u))` is the lift. `bilinLift_mul`: its cocycle is
  `s^{Q_a}`, because `bilinVal (h_a u) (h_a v) = s(u, v)^{D_{aa}}` and `s(·, -1)` is
  multiplicative.
- `bilinLift_comm` is the commutation rule. By `mul_mul_inv` of `CorootModel`, conjugation of
  `h̃_a(v)` by `z` multiplies it by `f(z̄, h_a v)/f(h_a v, z̄) = ∏_d s(z̄_d, v)^{D_{da} + D_{ad}}`.
  This is `s(m, v)^{Q_a}` with `m = α_a(z̄)`, by `hD` and the skew symmetry of the symbol
  (`SteinbergSymbol.swap`). On the other side, `inv_lift_mul_lift` gives
  `h̃(m⁻¹)⁻¹ h̃(v m⁻¹) = incl(c(m⁻¹, v))⁻¹ h̃(v)` in any such group. In particular, on a
  single coroot line, `z = h̃_a(u)` has `α_a(h_a(u)) = u²`, so the commutator of `h̃_a(u)` and
  `h̃_a(v)` is `s(u², v)^{Q_a} = s(u, v)^{2 Q_a}`, while the cocycle of the lifts is
  `s(u, v)^{Q_a}`.
- `bilinExt` is the resulting `TorusExt` (via `corootExt`), and `bilinExt_cocycle` gives its
  cocycles `s^{Q_a}`.

## The operators on pure elements

`bilinElt s D ε y u = (s(u,-1)^ε, y(u))`. `bilinExt_reflAut_elt` computes the operator
`θ_a = TorusExt.reflAut` on it:

`θ_a(bilinElt ε y u) = bilinElt (ε - m (Q_a + ∑_e D_{ae} y_e)) (y - m α_a^∨) u`,
with `m = ⟨α_a, y⟩`.

It follows from `θ_a(z) = h̃_a(α_a(z)⁻¹) z`, the evaluation `bilinVal_mulSingle_left` and
`symbol_pow_pow`. `mulSingle_zpow_mul` handles the second coordinate.

## The braid relations

By `satisfiesBraidRelations_of_lift` of `TorusExt`, it suffices to compare the two alternating
words of two distinct simple roots `a` and `c` on the lifts `h̃_γ(u)`. Write
`h̃_γ(u) = bilinElt (Q_γ) (e_γ + 0·e_a + 0·e_c) u` (`bilinExt_lift_eq`). Every operator keeps
the shape `y₀ + x e_a + z e_c`, and `bilin_step_fst` and `bilin_step_snd` give the new
`(ε, x, z)` as explicit integer polynomials. The coefficients involve:

- the pairings `⟨α_a, y₀⟩` and `⟨α_c, y₀⟩`;
- the sums `∑_e D_{ae} y₀_e` and `∑_e D_{ce} y₀_e`;
- `Q_a`, `Q_c`, `D_{ac}`, `D_{ca}`;
- the two Cartan entries.

These steps use `sum_mul_comb`, `vec_sub_fst` and `vec_sub_snd`.

`bilinExt_braid` unfolds the two words (`alternatingWord_two`, …, `alternatingWord_six`) in
each of the six cases of `simple_pairing_cases`, the six ordered pairs of Cartan entries
`(⟨α_a, α_c^∨⟩, ⟨α_c, α_a^∨⟩)` of two distinct simple roots: `(0, 0)`, `(-1, -1)`, `(-1, -2)`,
`(-2, -1)`, `(-1, -3)` and `(-3, -1)`. It applies the steps, eliminates
`D_{ca}` and one of `Q_a, Q_c` with `hD`, and checks the three resulting polynomial identities
with `ring` (`bilinElt_congr`). In the orthogonal case the hypothesis `hD0`
(`⟨α_a, α_c^∨⟩ = 0 → D_{ac} = 0`) is also used.

## The cover

`bilinCover` adds the torus part of Matsumoto's Lemma 7.2(b), `θ_σ(h̃_β(u)) = h̃_α(u)` when
`σ β = α` for simple roots `α, β`. It requires every simple root `j` to have an odd pairing
with some simple coroot (`hodd`), and applies `TorusExt.braidSection_lift_of_odd` to the braid
relations `bilinExt_braid`. `bilinCover_cocycle`: the cocycle at `a` is
`s^{Q_a}`. For a long simple root with `Q_a = 1` it is `s` itself.
