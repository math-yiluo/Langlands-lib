# Frobenius forms of geometric cyclic gradings

This module splits `GeometricDescentStatement` of
`Langlands.Endoscopy.Weighted.FacetTameDescentModel` into three statements and
proves the reduction (`geometricDescent_of_frobenius`). The three statements
are the steps of the Frobenius descent in Waldspurger, *Endoscopie et
changement de caractéristique*, §2.6. There the twisted Frobenius `φ ∘ Frob` of
the split group over `kbar = AlgebraicClosure k` gives a form `G_{d,v}` over
the finite residue field `k`. The cyclic grading descends to this form, and the
residual group is the group of rational points of the fixed group. The
statements are the inputs of this argument in the conventions of
`GeometricGrading` (`FacetGeometricGrading.lean`). This file states them and
does not prove them.

Throughout, `Γ : GeometricGrading t v w`, `kbc` is
`Lie.kernelBaseChangeLinearEquiv k kbar _ kbar` (Lie algebra of the base change
versus the `kbar`-points of the Lie algebra), and `Frob = arithmeticFrobenius k`.

## Definitions

- `formLie ψ X`: for an isomorphism `ψ : G_kbar ≅ H_kbar` of base changes of
  affine groups over `k` and a rational Lie vector `X ∈ Lie(G)(k)`
  (`RationalLie.Space G`), the image under the Lie map of `ψ` of the extension
  of scalars `X ⊗ 1` (`GeometricLie.extend`, read through `kbc`). This is the
  left side of the Lie clause of `Residual.Grading.Descends`.
- `GeometricGrading.twistLie Γ Y = ϑ(Ad(g)(Frob • Y))` on `Lie(Γ.S.G)(kbar)`.
  Here `ϑ = Γ.S.p.toSplitPinning.basedRootDatumAutLift Γ.twist` and
  `g = Γ.conj`. It is the Lie algebra version of `Γ.twistPoints ∘ Frob`. The
  field `Γ.frobeniusLie` says that on `Γ.S.expand z` it is
  `Γ.S.expand (t.frobenius (frobeniusOperator k) z)`.
- `GeometricGrading.Form Γ`, a *Frobenius form* of `Γ`:
  - a connected reductive affine group `G` over `k` with the rank bound of
    `Residual.Grading.rank`;
  - an isomorphism `ψ : G_kbar ≅ (Γ.S.G)_kbar`;
  - `frobenius`: on `kbar`-points, `ψ ∘ Frob_G = Γ.twistPoints ∘ Frob ∘ ψ`.
    This is the last clause of `Residual.Grading.Descends`, verbatim;
  - `lie`: a geometric Lie vector `Y` is fixed by `Γ.twistLie` if and only if
    `kbc⁻¹ Y = formLie ψ X` for some rational `X ∈ Lie(G)(k)`.

  The clause `lie` is Galois descent for Lie algebras. The Lie algebra of `G`
  is the fixed space of the Frobenius of `G` on `Lie(G) ⊗ kbar`, and by
  `frobenius` the map `ψ` carries that Frobenius to the twisted Frobenius.
- `GeometricGrading.Form.Action E`, for a form `E`:
  - an action `a` of the `m`-th roots of unity over `k`
    (`FiniteOrderAction.rootsGroup k Γ.m`) on `E.G`;
  - a smooth affine group `C` with a closed embedding `j : C ⟶ E.G` that
    represents the full fixed subgroup of `a`;
  - an isomorphism `ψC : C_kbar ≅ Γ.C` with `j_kbar ≫ ψ = ψC ≫ Γ.j`;
  - `grade`: a rational Lie vector `X` lies in the graded piece `grade a n` if
    and only if `formLie E.ψ X` lies in the graded piece `grade Γ.action n` of
    the action through `θ`.

  Mathematically `a` is the descent of the action through `Γ.θ`.
  `Γ.frobeniusPoints` says that the twisted Frobenius conjugates `θ` to
  `θ ^ Nat.card k`. This is the Galois equivariance of the action of `μ_m`, on
  which `Frob` acts by `ζ ↦ ζ ^ q`.

The remaining definitions are auxiliary, for the reduction:

- `GeometricGrading.expandHom Γ d` is `X ↦ kbc⁻¹ (Γ.S.expand X)` on
  `t.grade v d`.
- `Form.lieHom` is `formLie E.ψ` as an additive map. `Form.gradeLie E d` is the
  common grade carried into `Lie(E.G)(k)`, by inverting `lieHom` on its range.
- `Form.Action.gsmul` and `Form.Action.gradeAction` give the action of
  `rationalPoints A.C` on `t.grade v d` transported along `gradeLie`.
- `Form.Action.residual` is the `Residual t v` with `H = rationalPoints A.C`.
- `Form.Action.grading` is its `Residual.Grading`, with `groupEquiv` the
  identity.

## Statements

- `FrobeniusFormStatement`: every geometric cyclic grading `Γ` has a Frobenius
  form. This is the form `G_{d,v}` of §2.6. `Γ.twist` has finite order and
  `Γ.conj` is defined over a finite extension of `k`, so some power of
  `φ ∘ Frob` is a power of `Frob`. Hence `φ ∘ Frob` defines a continuous
  twisted Galois action, and Galois descent of affine groups gives `G` and `ψ`.
- `FrobeniusActionStatement`: on every Frobenius form `E` of `Γ` the action of
  `μ_m` and its full fixed group descend, compatibly with the graded pieces.
  `E.G` is smooth and `μ_m` is étale over `k` (since `(m : k) ≠ 0`), so the
  compatibility on points determines the descent.
- `FrobeniusGradeStatement`: suppose a chart `C` realizes `t` (`C.Realizes t`)
  and `t.Position v` holds. Let `z ∈ t.geometricGrade v d`, that is, `z`
  satisfies the descent equations of the tame operators with trivial Galois
  part. If also `t.frobenius (frobeniusOperator k) z = z`, then
  `z ∈ t.grade v d`. Thus the descent equations for the inertia and for the
  Frobenius imply those for every tame operator. Under the realization, the
  operators whose equations `z` satisfies come from a subgroup of the Galois
  group, and this subgroup contains the inertia and a Frobenius lift.
  `Transport.grade_le_geometricGrade` and
  `Transport.frobenius_eq_of_mem_grade` give the converse.

## The reduction

`geometricDescent_of_frobenius` proves `GeometricDescentStatement` from the
three statements. Given `Γ`, it takes a form `E` and an action `A`. With
`hfix` from `FrobeniusGradeStatement` applied to `C.Realizes t` and
`t.Position v`, the grading `A.grading` of `A.residual` descends `Γ`
(`Form.Action.descends`).

1. *Lie maps.* `Form.lieHom_injective`: the Lie map of the extension of scalars
   is injective (`Lie.lieKernelMapLinear_base_injective`, since `E.G` is
   smooth), `kbc` is an equivalence, and the Lie map of `ψ` has the left inverse
   given by the Lie map of `ψ⁻¹` (`Lie.targetMapLinear_comp`,
   `Lie.targetMapLinear_id`). For `X ∈ t.grade v d`, `twistLie_expand` (from
   `Γ.frobeniusLie` and `Transport.frobenius_eq_of_mem_grade` with
   `frobeniusOperator k`, whose inertia part is `1`) shows that
   `Γ.S.expand X` is fixed by `twistLie`. By `E.lie` it lies in the range of
   `lieHom`, which defines `gradeLie` with
   `lieHom (gradeLie d X) = kbc⁻¹ (Γ.S.expand X)` (`Form.lieHom_gradeLie`).
   This is the Lie clause of `Descends`. Injectivity of `gradeLie` follows, and
   `k`-linearity (`Form.gradeLie_smul`) holds because the extension of scalars
   is semilinear over `k → kbar`.
2. *Image* (`Form.Action.range_gradeLie`). If `d * m = n`, the range of
   `gradeLie d` is `grade A.a n`. Inclusion `⊆`: `Γ.expand_mem_grade` and
   `A.grade`. Inclusion `⊇`: for `Y ∈ grade A.a n`, `A.grade` gives
   `lieHom Y ∈ grade Γ.action n`. Let `z` be the coordinates of `kbc (lieHom Y)`.
   Then `z ∈ t.geometricGrade v d` by `Γ.grade`, and the expansion of `z` is
   fixed by `twistLie` by `E.lie`. So `z` is fixed by the Frobenius operator
   (`frobenius_eq_of_twistLie`, using injectivity of `Γ.S.expand`), and `hfix`
   puts `z` in `t.grade v d`. Then `Y = gradeLie d z` by injectivity of
   `lieHom`.
3. *Support.* From `Γ.support` and `Transport.grade_le_geometricGrade`.
4. *Residual group.* `rationalPoints A.C` is finite
   (`Langlands.GroupScheme.finite_rationalPoints`). A rational point `g` of
   `A.C` maps to a point of `E.G` fixed by `A.a` (`Form.Action.isFixed`, from
   `A.fixed`). Hence its adjoint action preserves every `grade A.a n`
   (`GradedNilpotent.smul_mem_lieWeightSpace_of_isFixed`) and so the range of
   `gradeLie d` (`Form.Action.smul_mem_range`; for `X = 0` directly, otherwise
   by the support and the image). Pulling the adjoint action back along the
   injective `gradeLie d` gives the `DistribMulAction` (`gradeAction`). With
   `groupEquiv` the identity, `equivariant` is `gradeLie_gsmul`.
5. *Descent data.* `ψ = E.ψ`, `ψC = A.ψC`, `L.m = Γ.m` by `rfl`, the Lie
   clause from step 1, the square `A.square`, and the Frobenius clause
   `E.frobenius`.
