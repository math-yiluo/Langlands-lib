# Swan conductors of sheaves: invariance and independence of the lisse open

Module `Langlands.Correspondence.Laumon.LocalTermsSwan`, namespace `Langlands.Henniart.Laumon`.
It imports `Langlands.Correspondence.Laumon.EulerPoincare` and proves elementary properties of
the Swan conductors defined there: Laumon's `s(V)` (`ladicSwan`, Laumon 1987, (2.1.2.5)), the
conductor `completionSwan` computed with a completion datum, and the point and sheaf conductors
`lissePointSwan` and `sheafSwan`. The two main results are that the Swan conductor of a sheaf at
a point may be computed on any nonempty open where the sheaf is lisse, and that the zero sheaf
has Swan conductor zero. Laumon uses both facts without comment in (2.2.1), p. 155.

## Representations

For representations `ρ`, `σ` of a group `G` over a commutative ring and a subgroup `S`:

- `map_fixedVectors_le`: an intertwiner `ρ → σ` maps the `S`-fixed vectors of `ρ` into those of
  `σ`;
- `map_coinvariantsKer_le`: an intertwiner maps the coinvariant kernel of `S` (the span of the
  `g v - v`, `g ∈ S`) into the coinvariant kernel;
- `toLinearMap_comp_symm`: an equivalence composed with its inverse is the identity;
- `map_fixedVectors_equiv`, `map_coinvariantsKer_equiv`: an equivalence of representations
  carries the fixed vectors, and the coinvariant kernel, of `S` onto those of the target.

## Slopes

Let `K` be a non-archimedean local field with separable closure `Ω`, and `f : H →* Gal(Ω/K)`.

- `slopeSummand_map_equiv`: an equivalence `e : A ≃ B` of finite representations of `H` carries
  each slope summand `slopeSummand f A μ` onto `slopeSummand f B μ`. Each summand is built from
  fixed vectors and coinvariant kernels of subgroups, so this follows from the previous section.
- `ladicSwan_eq_of_equiv`: `ladicSwan f A = ladicSwan f B` for equivalent `A` and `B`.
  The dimensions of the slope summands agree.
- `ladicSwan_eq_zero_of_subsingleton`: the Swan conductor of a representation on the zero space
  is zero.

## Sheaves

Let `C` be an integral scheme and `F` an `ℓ`-adic sheaf on `C`.

- `curveGenericPoint_ι`, `henselianPoint_ι`: the generic point `Spec K(C) → U` of a nonempty open
  `U`, and the punctured henselian neighbourhood `Spec K_Q → U` at a place `Q`, followed by the
  inclusion `U → C`, do not depend on `U`.
- `completionSwan_eq_of_restrict`: if `F` is lisse on the nonempty opens `U` and `U'`, then for
  every completion datum `D` the conductors `completionSwan` of `F|U` and `F|U'` computed with
  `D` agree. The two pullbacks of `F` to `Spec K_Q` are isomorphic, by the previous lemma and the
  composition isomorphism of pullbacks. The isomorphism of monodromy representations is then an
  equivalence, and `ladicSwan_eq_of_equiv` applies.
- `lissePointSwan_eq_of_restrict`: the same for `lissePointSwan`, which uses the same chosen
  completion choice on both sides.
- `sheafSwan_eq_lissePointSwan`: for every nonempty open `U` on which `F` is lisse,
  `sheafSwan C ℓ F z = lissePointSwan C ℓ U (F|U) z`. This is the clause of
  `LocalTermsStatement` saying that the Swan term is computed on any dense open where the sheaf
  is lisse.
- `sheafSwan_eq_zero_of_isZero`: if `F` is zero, then `sheafSwan C ℓ F z = 0` at every point `z`.
  The stalk of the local monodromy is a zero module.
