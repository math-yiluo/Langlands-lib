# Matsumoto's set and its left and right operators

The module `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.CoverSpace` builds a
version of the set on which Matsumoto lets two groups of permutations act (*Sur les
sous-groupes arithmétiques des groupes semi-simples déployés*), together with operators
generating these groups. Matsumoto defines the set `S ⊂ G_k × Ñ` of pairs `[g, ñ]` with `ñ`
over the `N`-component of `g`, and the left operators, in §6, printed p. 40 (PDF p. 41). He
obtains the right operators in §7, printed pp. 43–44 (PDF pp. 44–45), as the conjugates
`ρ = ι λ ι` of the left ones by the involution `ι[g, ñ] = [g⁻¹, ñ⁻¹]`. The module replaces the
coordinate `ñ` by a pair `(t, σ) ∈ H × W` through Tits's section, defines the right operators
directly, and uses a different sign convention for the Weyl operators; see the end of this
page.

## The coordinates `H × W`

Let `D` be integral Chevalley data over a field `K`, `T` a `TorusCover` over the same root
datum, and `W = weylPerms b`.

- `piX D T (t, σ) = t̄ · n(σ)` is the element of `N` given by the image `t̄` of `t` in the torus
  (through `D.torusHom ∘ T.proj`) and Tits's section `n(σ) = nsec D K σ`. It lies in `N`
  (`piX_mem_weylSub`) and has Weyl element `σ` (`weylPart_piX`).
- Every point of `N` is of this form (`exists_piX_eq`). Two coordinates with the same image
  differ by an element of `A` acting on `t` (`exists_incl_of_piX_eq`): the Weyl elements agree,
  and the torus parts agree up to `ker T.proj = A`.
- `lamX T i` and `rhoX T i` act on coordinates and lift left and right multiplication by
  `n_i` (`piX_lamX`, `piX_rhoX`):
  - `lamX`: if `σ⁻¹(α_i) > 0`, then `(t, σ) ↦ (θ_i t, s_i σ)`; otherwise
    `(t, σ) ↦ (θ_i(t) h̃_i(-1), s_i σ)`;
  - `rhoX`: if `σ(α_i) > 0`, then `(t, σ) ↦ (t, σ s_i)`; otherwise
    `(t, σ) ↦ (t · θ_{σ s_i}(h̃_i(-1)), σ s_i)`.
- These two formulas rest on two facts. `torusHom_proj_theta_mul_nsec` says that `θ_σ` lifts
  conjugation by `n(σ)`. The multiplication rules `nsec_simple_mul` and `nsec_mul_simple`
  handle Tits's section. `reflectChar_eq` identifies the reflected character with
  `h_i(χ(α_i)⁻¹) χ`.
- `piX_incl_mul`, `piX_lift_mul`, `piX_mul_theta_lift`: multiplying `t` by an element of `A`,
  by a lift `h̃_i(s)` on the left, or by `θ_σ(h̃_i(s))` on the right changes `π` accordingly.

## Matsumoto's set

`Sset D T` is the set of pairs `(g, (t, σ))` with `g ∈ D.chevSub K` whose Bruhat middle factor
is `bruhatN D K g = piX D T (t, σ)`. The map `base` forgets the coordinates. `A` acts through
`incl` on `t` (`smul_val`, `base_smul`).

- `fibreData` says that the fibres of `base` are free `A`-orbits, in the sense of
  `FibreData` of `CommutingActions`.
- `exists_base_eq` says that `base` is onto the Chevalley group.
- `bijective_of_cover` says that a self-map of `S` that commutes with `A` and covers a
  bijection of the Chevalley group is bijective.

## The operators

For `u ∈ U⁺` and a simple root `i`:

- `lamUFun` and `rhoUFun` multiply `g` by `u` on the left or on the right and keep the
  coordinates, since `bruhatN` is invariant under `U⁺` (`bruhatN_pos_mul`,
  `bruhatN_mul_pos`).
- `lamWFun T hspan i` multiplies `g` on the left by `n_i`. By the dichotomy
  `bruhatN_wn_mul_cases`, the middle factor of `n_i g` is either `h_i(s) · bruhatN g`, the
  torus case, or `n_i · bruhatN g`, the Weyl case. In the torus case the operator multiplies
  `t` on the left by `h̃_i(s)`. In the Weyl case it applies `lamX`. The lemmas
  `lamWFun_of_torus` and `lamWFun_of_weyl` evaluate it in the two cases.
- `rhoWFun T hspan i` is the symmetric right operator: right multiplication of `t` by
  `θ_σ(h̃_i(s))` in the torus case, `rhoX` in the Weyl case (`rhoWFun_of_torus`,
  `rhoWFun_of_weyl`).

All four operators cover the corresponding translations (`base_lamUFun`, `base_rhoUFun`,
`base_lamWFun`, `base_rhoWFun`) and commute with `A` (`lamUFun_smul`, …, `rhoWFun_smul`, from
`lamX_incl_mul`, `rhoX_incl_mul` and the centrality of `A`). By `bijective_of_cover` they are
permutations: `lamU`, `rhoU`, `lamW`, `rhoW`.

## Comparison with Matsumoto's operators

Here `n_i = D.wn i = x_i(1) x_{-i}(-1) x_i(1)` is Matsumoto's `w_i(1)`. So `lamW` covers left
multiplication by `w_i(1)`, `rhoW` covers right multiplication by `w_i(1)`, and `rhoU u`
covers right multiplication by `u`. In the source:

- `λ_α` covers left multiplication by `w_α(-1) = w_α(1)⁻¹` (printed p. 40), with a torus
  factor `h̃_α(t⁻¹)` in the torus case; its inverse covers left multiplication by `w_α(1)`
  (printed p. 41);
- the right operators are `ρ(h̃) = ι λ(h̃) ι`, `ρ(u) = ι λ(u) ι` and `ρ_α = ι λ_α ι`
  (printed p. 44). Thus `ρ(u)` covers `g ↦ g u⁻¹` and `ρ_α` covers `g ↦ g w_α(1)`;
- the commutation calculation on printed p. 46 compares `λ_α` with `ρ_β⁻¹`, which cover
  `g ↦ w_α(-1) g` and `g ↦ g w_β(-1)`.

So `lamW` and `rhoW` are not literally Matsumoto's `λ_α` and `ρ_β`. They are operators of
the same kind, covering the translations by `w_α(1)` on the left and by `w_β(1)` on the right,
in the coordinates `(t, σ)`. The properties the construction needs are proved for them
directly: the commutation in `Commutation` and the relations in `TorusOperators`.
