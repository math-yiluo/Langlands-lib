# The weight filtration of `U(χ)(R)` and its cyclic cocycles

Module `Langlands.GroupScheme.Dynamic.IntegralWeightFiltration` works with an affine group
`G = Spec B` over an arbitrary commutative ring `R`, given by a group functor
`F : CommAlgCat R ⥤ GrpCat` corepresented by `B` (`groupScheme F e`), and a cocharacter
`χ : 𝔾_{m,R} ⟶ G`. Conjugation through `χ` makes `B` a `ℤ`-graded algebra, with coaction
`coaction χ : B ⟶ B[T, T⁻¹]` and weight-`n` components `(coaction χ b).coeff n`. The module
filters the group of `R`-points of `U_G(χ)` by weight and proves that, when `B` is finitely
generated and `m` is invertible in `R`, every cocycle of a cyclic group of order `m` acting
through an endomorphism fixing `χ` is a coboundary:

- `exists_eq_inv_mul_comp`: if `φ : G ⟶ G` satisfies `χ ≫ φ = χ`, the `m`-th iterate of
  `x ↦ x ≫ φ` is the identity on the `R`-points, `IsUnit (m : R)` and `B` is of finite type
  over `R`, then every `a ∈ U_G(χ)(R)` with `a φ(a) ⋯ φ^{m-1}(a) = 1` (stated with
  `partialProd (compHom φ) a m = 1`) equals `b⁻¹ φ(b)` for some `b ∈ U_G(χ)(R)`.

This is the integral form of the vanishing of `H¹(ℤ/m, U)` for a unipotent group `U` on which
`m` is invertible: `U_G(χ)` is filtered by subgroups whose graded pieces are vector groups, the
weight pieces of the dynamic description of `U_G(χ)` (Conrad–Gabber–Prasad, *Pseudo-reductive
groups*, §2.1), and the group-theoretic dévissage of
`Langlands.GroupTheory.FilteredCyclicCocycle.exists_eq_inv_mul_map` removes a cocycle one
graded piece at a time.

## Points over algebras

For an `R`-algebra `D`, `RingCoordinates.algHom x : B →ₐ[R] D` classifies a point
`x : specOver R D ⟶ G.X`.

- `ofAlgHom_eq_map`, `algHom_eq`: `algHom x` is the map given by the corepresentation `e`
  applied to `x` through `affinePointsEquiv`.
- `algHom_mul`: `algHom (x * y) = (productMap (algHom x) (algHom y)).comp (comul e)`.
- `algHom_inv`: `algHom x⁻¹ = (algHom x).comp (antipode e)`.
- `unitHom D`: the classifying map `algHom 1` of the identity point.
- `algHom_mul_sub_mem`: if every product `(x(b) - 1(b)) (y(c) - 1(c))` lies in an additive
  subgroup `J ⊆ D`, then `(xy)(b) - x(b) - y(b) + 1(b) ∈ J`. The proof expands the
  comultiplication of `b` as a sum of pure tensors and uses
  `x(b) = (x ⊗ 1)(Δ b)`, `y(b) = (1 ⊗ y)(Δ b)`, `1(b) = (1 ⊗ 1)(Δ b)`.
- `unitHom_antipode`: `1(S b) = 1(b)`, from `1⁻¹ = 1`.
- `pointRing_comp_hom`, `algHom_comp_hom`: composing a point with an endomorphism `g` of
  `G.X` precomposes its classifying map with the ring map of `g`.

## The orbit map

Write `L = R[T, T⁻¹]`.

- `laurentBase : specOver R L ⟶ Spec R` is the structure morphism.
- `laurentPoint χ` is the point `χ(T)` of `G` over `Spec L`.
- `orbitHom χ` is the group homomorphism from the `R`-points of `G` to the `L`-points,
  `x ↦ χ(T) x χ(T)⁻¹`.
- `pointRing_orbitHom`: the classifying map of `orbitHom χ x` is `coaction χ` followed by the
  classifying map of `x` applied to the coefficients.
- `algHom_orbitHom_coeff`: the coefficient of `T^n` in `(orbitHom χ x)(b)` is
  `x((coaction χ b).coeff n)`.
- `orbitHom_comp`: if `χ ≫ φ = χ`, then `orbitHom χ (x ≫ φ) = orbitHom χ x ≫ φ`.
- `counit_weightCoeff`: the counit kills the components of nonzero weight and is the counit
  on the weight-`0` component. It is the general-ring form of the field-level lemma
  `counit_coeff_coaction` of module `Langlands.GroupScheme.Dynamic.CoactionContracting`, with
  the same proof from the fact that the identity point
  centralizes `χ`.

## Order of Laurent polynomials and points near the identity

- `orderGe k`: the additive subgroup of Laurent polynomials whose coefficients vanish in
  degrees `< k`; `orderGe_anti` and `mul_mem_orderGe` (`orderGe a · orderGe b ⊆ orderGe (a+b)`).
- `nearOne F e k` (for `k : ℕ`): the subgroup of `L`-points `y` with
  `y(b) - 1(b) ∈ orderGe k` for every `b`. It is closed under products by
  `algHom_mul_sub_mem` with `J = orderGe (2k)`, and under inverses by `algHom_inv` and
  `unitHom_antipode`. `comp_mem_nearOne`: it is stable under composition with a monoid
  endomorphism of `G.X`.

## The weight filtration

For `j : ℕ`:

- `weightFiltration χ j` is the preimage of `nearOne F e (j + 1)` under `orbitHom χ`.
  `mem_weightFiltration`: `x` lies in it exactly when `x(c_n(b)) = ε(c_n(b))` for all `b`
  and all `n ≤ j`, where `c_n(b)` is the weight-`n` component of `b` and `ε` the counit.
- `mem_weightFiltration_zero`: the step `j = 0` is the group of `R`-points of `U_G(χ)`
  (`Dynamic.unipotent χ`), by the coordinate description `mem_unipotent_iff`.
- `weightFiltration_succ_le`: the filtration is decreasing.
- `exists_weightFiltration_eq_bot`: if `B` is of finite type over `R`, some step is trivial.
  Take generators `s` of `B` and `N` bounding the weights occurring in their coactions; a
  point in step `N` agrees with the identity on every weight component of every generator,
  hence on the generators (each is the sum of its weight components), hence everywhere.
- `gradedCoeff χ j x : B → R`: the coefficient of `T^{j+1}` in `x(T)(b) - 1(b)`, where
  `x(T) = orbitHom χ x`; `gradedCoeff_apply` identifies it with `x(c_{j+1}(b))`.
- `gradedCoeff_mul`: it is additive on step `j`, by `algHom_mul_sub_mem` with
  `J = orderGe (2j + 2)`.
- `gradedCoeff_eq_zero_iff`: on step `j` its kernel is step `j + 1`.
- `unitConj χ r x = χ(r) x χ(r)⁻¹` for a unit `r` of `R`; `pointRing_unitConj`: it multiplies
  the weight-`n` values by `r^n`; `unitConj_mem`: it preserves each step;
  `gradedCoeff_unitConj`: it multiplies `gradedCoeff χ j` by `r^{j+1}`.
- `exists_nsmul_gradedCoeff`: if `m` is invertible in `R`, every value of `gradedCoeff χ j`
  on step `j` is `m` times another one: with `r = m⁻¹`, the point `y = (χ(r) x χ(r)⁻¹)^{m^j}`
  has `m · gradedCoeff χ j y = m^{j+1} r^{j+1} gradedCoeff χ j x = gradedCoeff χ j x`.
- `comp_mem_weightFiltration`: each step is stable under `x ↦ x ≫ φ` when `χ ≫ φ = χ`.

## Cyclic cocycles

- `compHom φ`: the endomorphism `x ↦ x ≫ φ` of the group of `R`-points; `compHom_apply`.
- `exists_eq_inv_mul_comp`: the statement above. The proof applies
  `FilteredCyclicCocycle.exists_eq_inv_mul_map` to the weight filtration with graded maps
  `gradedCoeff χ j` valued in `B → R`, on which multiplication by `m` is injective because
  `m` is a unit.
