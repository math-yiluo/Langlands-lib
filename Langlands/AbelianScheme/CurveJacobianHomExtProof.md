# Homomorphisms out of the Jacobian of a curve are determined by `[P₁] - [P₂]` (proof)

Module `Langlands.AbelianScheme.CurveJacobianHomExtProof`, namespace
`Langlands.AbelianScheme`. The module proves the proposition
`CurveJacobianHomExtStatement` of the module
`Langlands.AbelianScheme.CurveJacobianHomExtStatement`:

```text
theorem curveJacobianHomExtStatement : CurveJacobianHomExtStatement.{u}
```

For a field `k`, a smooth proper geometrically connected curve
`c : C ⟶ Spec k` and a Jacobian pair `(J, F)` of `c` (`IsCurveJacobianPair c J F`,
module `Langlands.AbelianScheme.CurveJacobianPair`), two homomorphisms
`f g : J ⟶ B` to an abelian scheme `B` over `Spec k` with
`F ≫ hom f = F ≫ hom g` are equal. The theorem depends on the axioms
`propext`, `Classical.choice` and `Quot.sound` only, and has the single
universe parameter `u`.

## Auxiliary declarations

Throughout, `c : C ⟶ Spec k` is smooth of relative dimension one and proper,
and for a `k`-scheme `T` the curve `C_T` is `pullback c T.hom`.

- `picardZeroPointHom c hr T : picardSubgroupDegreeZero c T →* (T ⟶ J)`.
  For a representation `r` of the degree-zero Picard functor `Pic⁰_{C/k}` by a
  group object `J` over `Spec k` with `hr : IsPicardZeroMul c r`, this sends a
  class `L ∈ Pic(C_T)` of fibrewise degree zero to the `T`-point
  `r.homEquiv.symm` of the image of `L` in the fppf sheafification. It is a
  group homomorphism because `IsPicardZeroMul` says that tensor product of
  line bundles goes to the group law of `J`. `picardZeroPointHom_apply`
  unfolds it.
- `IsCurveJacobianPair.homEquiv_symm_curvePointDifference`: if
  `F = (r.homEquiv.symm (curveDiagonalDifference c)).left` (the third clause
  of `IsCurveJacobianPair`), then for `T`-points `x, y` of `C` over `k` the
  point of `J` classifying `curvePointDifference c x y` (the class
  `𝒪(Γ_x) ⊗ 𝒪(Γ_y)⁻¹`) is `pullback.lift x y ≫ F`. The proof pulls
  `curveDiagonalDifference c` back along `(x, y) : T ⟶ C ×_k C`
  (`curvePointDifference_map`), and uses the naturality of the sheafification
  unit and of the representing equivalence (`r.comp_homEquiv_symm`).
- `abelClass_eq_picOfClosedPoint`: if a point `D` of `Hilb¹_{C/k}(T)` has the
  ideal sheaf of a closed point `P` of `C_T`, then `abelClass c D` (the dual of
  the ideal sheaf of `D`) is `Scheme.Pic.ofClosedPoint K P` (the class
  `𝒪_{C_T}(P)`, the dual of the ideal sheaf of `P`) for any structure of `C_T`
  as a smooth curve over a field `K`. Both sides are the same term.
- `pointOfClosedPoint_fst_comp` and `curveGraphDivisor_pointOfClosedPoint`:
  for a field `K ⊇ k` that is algebraically closed and a closed point `P` of
  `C_K`, Mathlib's `pointOfClosedPoint` gives a section `Spec K ⟶ C_K` through
  `P`. Its first projection `x_P : Spec K ⟶ C` is a `K`-point of `C` over `k`.
  The graph of `x_P` (`curveGraphDivisor`) is cut out by the kernel of
  `⟨x_P, 𝟙⟩ : Spec K ⟶ C_K`, which is the section through `P`. By
  `Scheme.ker_pointOfClosedPoint` of the `weil-conjectures` package, its ideal
  sheaf is the ideal sheaf of `P`.
- `mem_of_picDegreeHom_eq_one`: let `X` be a smooth proper integral curve over
  an algebraically closed field `K`. A subgroup `H` of `Pic(X)` that contains
  `𝒪(P) ⊗ 𝒪(Q)⁻¹` for all closed points `P, Q` contains every class of
  degree zero. Proof: `X` is noetherian and has a closed point `P₀`. By
  induction on divisors (`Finsupp.induction_linear`),
  `𝒪(D) ⊗ 𝒪(P₀)^{-deg D} ∈ H` for every divisor `D`. Indeed
  `𝒪(n P) ⊗ 𝒪(P₀)^{-n} = (𝒪(P) ⊗ 𝒪(P₀)⁻¹)^n`, and both sides are
  multiplicative in `D`. Every class is `𝒪(D)` for some divisor `D`, since
  `Scheme.exists_divisorClassGroup_addEquiv_pic` identifies the divisor class
  group with `Pic(X)` through `Divisor.toPic`. Its degree is `deg D` by
  `Scheme.picDegreeHom_toPic`. So a class of degree zero is `𝒪(D)` with
  `deg D = 0`, and it lies in `H`.
- `IsCurveJacobianPair.comp_eq_of_isAlgClosed`: for an algebraically closed
  field `K ⊇ k` and a point `x : Spec K ⟶ J` over `k`,
  `x.left ≫ hom f = x.left ≫ hom g`.

## Proof of `IsCurveJacobianPair.comp_eq_of_isAlgClosed`

Let `T = Spec K` over `k` and let `r` be the representation of
`IsCurveJacobianPair c J F`. For a homomorphism `φ : J ⟶ B`, composing
`picardZeroPointHom c hr T` with `a ↦ a ≫ φ` gives a group homomorphism
`ψ_φ : picardSubgroupDegreeZero c T →* (T ⟶ B)`. Postcomposition with a
homomorphism of group objects is a group homomorphism (`MonObj.mul_comp`). Let
`H ⊆ Pic(C_K)` be the image of the equalizer of `ψ_f` and `ψ_g`.

1. For `K`-points `y, z` of `C`, the class `curvePointDifference c y z` lies in
   `H`. Its point of `J` is `pullback.lift y z ≫ F`, and `F ≫ f = F ≫ g`.
2. `C_K` is smooth of relative dimension one, proper and integral over `K`
   (`smoothOfRelativeDimension_and_isProper_and_geometricallyIntegral_pullback_snd`
   of the package; geometric integrality of `c` comes from
   `GeometricallyIntegral.of_smooth_of_geometricallyConnected`). For closed
   points `P, Q` of `C_K`, the class `𝒪(P) ⊗ 𝒪(Q)⁻¹` is
   `curvePointDifference c x_P x_Q` (by `abelClass_eq_picOfClosedPoint` and
   `curveGraphDivisor_pointOfClosedPoint`), so it lies in `H` by step 1.
3. By `exists_toSheafify_app_eq_of_isAlgClosed` of the package, the section
   `r.homEquiv x` of the sheafification comes from a class `L` of the
   degree-zero subfunctor over `T`. Evaluating the fibre degree condition at
   `𝟙 T` (with `baseChangeMap_id` and `Pic.map_id`) shows that `L` has degree
   zero on `C_K`. Then `mem_of_picDegreeHom_eq_one` and step 2 give `L ∈ H`.
4. So `L` is the image of some `M` in the equalizer of `ψ_f` and `ψ_g`, and
   `x = picardZeroPointHom c hr T M`. Taking `.left` of `ψ_f M = ψ_g M` gives
   `x.left ≫ hom f = x.left ≫ hom g`.

## Proof of `curveJacobianHomExtStatement`

`J` is reduced, since it is smooth over a field (`isReduced_of_smooth` of the
package). Both `hom f` and `hom g` are morphisms over `Spec k`, and `B` is
separated over `Spec k`. By Mathlib's `ext_of_fromSpecResidueField_eq`
(applied to the dense set of all points), it suffices that
`Spec κ(p) ⟶ J ⟶ B` agree for `f` and `g` at every point `p` of `J`. Let `K`
be an algebraic closure of `κ(p)`, made a `k`-algebra through
`k → κ(p) → K`. The composite `Spec K ⟶ Spec κ(p) ⟶ J` is a `K`-point of `J`
over `k`, so step 4 above applies to it. `Spec K ⟶ Spec κ(p)` is surjective,
hence dominant, and Mathlib's `ext_of_isDominant_of_isSeparated` cancels it.
So `hom f = hom g`. Homomorphisms of abelian schemes are homomorphisms of the
underlying group objects (in additive notation), and these are determined by
their underlying morphisms (`Grp.hom_ext`, `Over.OverMorphism.ext`). Hence
`f = g`.

## Relation to the source

J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Storrs, 1984),
Springer 1986, author's revision of June 12, 2021 (registered as
`milne-jacobian-varieties-1986-author-2021`), Proposition 6.4 (PDF p. 20)
gives a unique homomorphism `ψ : J → A` with `ψ ∘ F = φ`. This module proves
the uniqueness. Milne derives uniqueness from Proposition 6.1 (PDF pp. 19–20):
for a curve with a rational point `P`, `J` is the `g`-fold sum of `f^P(C)`, and
the general case follows by a finite Galois extension of `k`. The proof here
takes a different route. It does not use the surjectivity of the sum map
`C^{(g)} → J`. Over an algebraically closed field `K`, it writes every
degree-zero class on `C_K` as a product of classes `[P] - [Q]`. It then
descends from the geometric points of `J` to `J` itself, using that `J` is
reduced and `B` separated, in place of Galois descent. The argument does not
distinguish genus zero, which Milne's §6 excludes.
