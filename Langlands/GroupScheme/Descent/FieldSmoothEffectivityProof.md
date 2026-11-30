# Effective descent of smooth group schemes along field extensions: proof

The module `Langlands.GroupScheme.Descent.FieldSmoothEffectivityProof` (namespace
`Langlands.GroupScheme.Descent.FieldSmooth`) proves
`Langlands.GroupScheme.Descent.FieldSmoothGroupSchemeDescentStatement` (module
`Langlands.GroupScheme.Descent.FieldSmoothEffectivityStatement`) as the theorem
`fieldSmoothGroupSchemeDescent`: for a field extension `K → K'` in one universe, every Čech
descent datum along `Spec K' ⟶ Spec K` on a smooth, separated `K'`-group scheme of finite
type has a solution, and the descended `K`-group scheme is smooth, separated, locally of finite
type and quasi-compact over `K`.

This is the case of fields of Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5
Theorem 1, printed p. 157, proved on printed p. 160 (PDF p. 167; literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`, file SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`). The Lean proof follows
BLR's first two steps (a limit argument down to a finitely generated `K`-subalgebra `C` of `K'`,
then a closed point of `Spec C`) and replaces their Galois descent by descent along a finite
flat cover through invariant quasi-affine opens.

## Descent along a finitely generated algebra

`exists_solution_of_finiteType K C G D`: let `C` be a nonzero finitely generated `K`-algebra,
`G` a group scheme over `Spec C` that is smooth, separated and quasi-compact, and `D` a datum
along `Spec C ⟶ Spec K`. Then `D` has a solution whose structure morphism is smooth,
separated, locally of finite type and quasi-compact.

1. Choose a maximal ideal `m` of `C` (`Ideal.exists_maximal`). The field `C/m` is finitely
   generated over `K`, hence finite over `K` by Zariski's lemma (Mathlib's
   `finite_of_finite_type_of_isJacobsonRing`). Let `q : Spec (C/m) ⟶ Spec C` be the closed
   point. The composite `q ≫ (Spec C ⟶ Spec K)` is `Spec (C/m) ⟶ Spec K`, which is finite,
   flat, surjective and locally of finite presentation.
2. The base change `Gq` of `G` to `C/m` is smooth, separated and quasi-compact over the field
   `C/m`, hence locally noetherian and quasi-compact, that is, noetherian. By
   `exists_isAmple_of_smooth` (module `Langlands.GroupScheme.FieldSmoothGroupAmple`) it has an
   ample line bundle.
3. `Datum.exists_solution_of_ample` (module
   `Langlands.GroupScheme.Descent.FiniteAmpleInvariantCover`) solves the restricted datum
   `D.refine q`, along the finite flat surjective morphism `Spec (C/m) ⟶ Spec K`, with a
   solution `t` whose structure morphism has the four properties.
4. `Datum.fppfSolutionOfRefinement q t` (module
   `Langlands.GroupScheme.Descent.FppfReverseRefinement`) turns `t` into a solution of `D`
   with the same descended group scheme `t.obj`.

BLR instead use a section of `Spec C ⟶ Spec K` when `[C/m : K] = 1` (§6.1 Lemma 5) and
otherwise replace `K'` by `C/m` and reduce to Galois descent. Step 4 needs neither: a solution
on the fppf refinement `Spec (C/m) ⟶ Spec K` of the cover `Spec C ⟶ Spec K` gives a solution
on the cover itself.

## A smooth model over a finitely generated subalgebra

`exists_smoothModel K K' G`: a smooth, separated, quasi-compact group scheme `G` over `K'` is
isomorphic to the base change of a group scheme `𝒢₀` over `Spec C₀`, for a finitely generated
`K`-subalgebra `C₀` of `K'`, with `𝒢₀` smooth, separated, locally of finite presentation and
quasi-compact over `C₀`. `FiniteCoefficient.exists_separatedGroupModel` (module
`Langlands.GroupScheme.Descent.FiniteCoefficientSeparatedGroup`) gives a separated, finitely
presented, quasi-compact model `M.group` over a finitely generated `K`-subalgebra
`M.coefficients`. Its base change to `K'` is isomorphic to `G`, hence smooth
(`smooth_of_iso`), and `Smooth.exists_fg_subalgebra_of_smooth_pullback_snd` gives a finitely
generated `M.coefficients`-subalgebra `V` of `K'` over which the base change is smooth. `V`
is finitely generated over `K` (`Algebra.FiniteType.trans`), and `C₀` is `V` viewed as a
`K`-subalgebra, with `𝒢₀` the base change of `M.group` to `V`. The isomorphism of `G` with
the base change of `𝒢₀` to `K'` is `M.iso`, from `G` to the direct base change of `M.group`
along `Spec K' ⟶ Spec M.coefficients`, followed by the inverse of `pullbackComparison`
(module `Langlands.GroupScheme.Descent.Data`), which identifies the direct base change of
`M.group` to `K'` with the iterated base change through `V`.

## The finitely generated stages

For a `K`-subalgebra `C₀` of `K'`, `StageIndex C₀` is the type of finitely generated
`K`-subalgebras of `K'` containing `C₀`, ordered by inclusion, and `stages C₀` the inclusion
into subalgebras. It is directed (`C ⊔ C'`), and if `C₀` is finitely generated every element
`a` of `K'` lies in the stage `C₀ ⊔ K[a]` (`stages_cover`). Hence, by
`P2MW.S_AlgebraicGeometry_SubalgebraStages_nonempty_isLimit_cone.LimBC.nonempty_isLimit_specCone`
(module `Langlands.AnthropicFLT.P2M.Sol.S_AlgebraicGeometry_SubalgebraStages_nonempty_isLimit_cone`,
from the Anthropic Lean formalization of Fermat's Last Theorem, as ported in the Library), the
cone `SubalgebraStages.specCone` is a limit cone: `Spec K'` with the maps `Spec K' ⟶ Spec C` is
a limit of the cofiltered diagram `C ↦ Spec C` of affine schemes.

## The theorem

`fieldSmoothGroupSchemeDescent`. Let `G` and `D : Datum (Spec K' ⟶ Spec K) G` be given.

1. `exists_smoothModel` gives `C₀`, `𝒢₀` and `e₀ : G ≅ lam*𝒢₀`, where
   `lam = Spec K' ⟶ Spec C₀`. The transported datum `D.transport e₀` is a datum on `lam*𝒢₀`.
2. Over the stages, `ρ_C : Spec C ⟶ Spec K` and `τ_C : Spec C ⟶ Spec C₀` are natural, and
   their composites with the limit legs are `Spec K' ⟶ Spec K` and `lam`
   (`SubalgebraStages.specLeg_specHom`, `SubalgebraStages.specLeg_specTrans`).
   `DirectDatum.exists_level_datum` (module
   `Langlands.GroupScheme.Descent.DirectDatumSpreading`), applicable because `𝒢₀` is
   quasi-compact, separated (hence quasi-separated) and locally of finite presentation over
   `C₀` and `Spec K` is affine, gives a stage `C`
   and a datum `E_C` along `ρ_C` on `τ_C*𝒢₀` whose restriction along `Spec K' ⟶ Spec C` is
   compatible with `D.transport e₀` through `pullbackComparison`.
3. `τ_C*𝒢₀` is smooth, separated and quasi-compact over `C`, and `C` is a nonzero finitely
   generated `K`-algebra, so `exists_solution_of_finiteType` gives a solution `s` of `E_C`
   with the four properties.
4. `Solution.reindex` (module `Langlands.GroupScheme.Descent.SolutionRefinement`) restricts
   `s` along the square formed by `Spec K' ⟶ Spec C`, `Spec K' ⟶ Spec K` and the identity of
   `Spec K`; `Solution.mapIso` along the compatible comparison and then along `e₀.symm`
   (`Datum.compatible_transport_inv`) gives a solution of `D`. Its group scheme is the base
   change of `s.obj` along the identity of `Spec K`, so its structure morphism has the four
   properties of that of `s.obj`.

## Dependencies

Besides the modules named above, the proof uses
`Langlands.GroupScheme.Descent.LimitHomSpreading` (through `DirectDatumSpreading`). All
schemes lie in one universe `u`.
