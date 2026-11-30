# Proof of Renard VI.4.5, Proposition: the center of M(G)[π] is ℂ[T/⁰G], acting on π ⊗ ω by ω(t)

`Langlands.CuspidalSupport.rationalInertiaBlockCenterEvaluation` proves exactly the
published
`Langlands.CuspidalSupport.RationalInertiaBlockCenterEvaluationStatement.{uF, uV}`
(module
`Langlands.Representation.CuspidalSupport.RationalInertiaBlockCenterEvaluationStatement`,
[statement](RationalInertiaBlockCenterEvaluationStatement.md)), with the field
universe `uF` and the carrier universe `uV` independent and arbitrary.

Source: David Renard, *Représentations des groupes réductifs p-adiques*, French
version dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`: the first
Proposition of VI.4.5 and its proof, printed p.160 / PDF p.166; VI.3.2(i), printed
pp.143–144 / PDF pp.149–150; the Theorem of VI.4.1, printed pp.150–151 / PDF
pp.156–157; the Proposition of VI.4.4, printed p.159 / PDF p.165; A.X, printed
p.269 / PDF p.275.

## What is proved

Under every premise of the statement (an arbitrary nonarchimedean local field `F`,
a connected reductive `G` over `F`, a maximal split torus `i`, a generic
cocharacter `ν`, explicit `StandardCocharacterStatement`, relative-root-system and
standard-unipotent-closedness premises, local compactness, the nonarchimedean group
property and Hausdorffness of `H = G(F)`), let `π` be an irreducible smooth complex
representation of `H`, cuspidal in the sense of `Aubert.General.IsCuspidal`, and
`T` the infimum of the kernels of the unramified characters `ω` with
`π ⊗ ω ≅ π`. Then there is a ring isomorphism

`e : MonoidAlgebra ℂ (T ⧸ (rationalCommonNormKernel G).subgroupOf T) ≃+*
CatCenter (RationalInertiaBlock G (rationalInertiaBaseLift G π))`

such that `e (MonoidAlgebra.single 1 c)` acts on every object of the block as
`c • 𝟙`, and, for every `t ∈ T` and every unramified `ω` whose twist
`rationalUnramifiedTwist G ω (rationalInertiaBaseLift G π)` lies in the block, the
image of the class of `t` acts on that twist as `ω(t) • 𝟙`.

The theorem has no hypotheses of its own; no admissibility, compactness,
finite-dimensionality, splitness, characteristic, finite-length, countability,
finite-index or finite-stabilizer premise is added. The axioms used are `propext`,
`Classical.choice` and `Quot.sound`.

## Proof

The Lean term is one application:

```
rationalInertiaBlockCenterEvaluation_of_inputs rationalNormKernelOrbit.{uF, uV}
  rationalSummandHomEquivalence.{uF, uV} rationalSummandCenterGroupAlgebra.{uF, uV}
```

- `rationalInertiaBlockCenterEvaluation_of_inputs` (module
  `RationalInertiaBlockCenterEvaluationReduction`,
  [Markdown](RationalInertiaBlockCenterEvaluationReduction.md)) derives
  `RationalInertiaBlockCenterEvaluationStatement.{uF, uV}` from
  `RationalNormKernelOrbitStatement.{uF, uV}`,
  `RationalSummandHomEquivalenceStatement.{uF, uV}` and
  `RationalSummandCenterGroupAlgebraStatement.{uF, uV}`.
- `rationalNormKernelOrbit` (module `RationalNormKernelOrbitProof`,
  [Markdown](RationalNormKernelOrbitProof.md)) proves VI.3.2(i).
- `rationalSummandHomEquivalence` (module `RationalSummandHomEquivalenceProof`,
  [Markdown](RationalSummandHomEquivalenceProof.md)) proves the Theorem of VI.4.1.
- `rationalSummandCenterGroupAlgebra` (module
  `RationalSummandCenterGroupAlgebraProof`,
  [Markdown](RationalSummandCenterGroupAlgebraProof.md)) proves the Proposition of
  VI.4.4.

### The route inside the reduction

After the premises are introduced and the instances fixed by the statement are
recreated:

1. **A summand ρ.** The first clause of VI.3.2(i) gives an irreducible
   `H⁰`-subrepresentation `W` of `Res π`, with `H⁰ = rationalCommonNormKernel G`.
   `restrictionSummand` (module `RationalNormKernelSummand`) makes it a smooth
   irreducible representation `ρ` of `H⁰` with carrier in `Type uV`
   (`restrictionSummand_isIrreducible`), with the injective inclusion
   `j = restrictionSummandι` into `Res π`.
2. **The equivalence.** The VI.4.1 Theorem for `ρ` and `j` puts the compact
   induction `I` of `ρ` in the block, as an object `X`, and makes
   `preadditiveCoyonedaObj X` an equivalence, hence full and faithful.
3. **The algebra isomorphism.** The Proposition of VI.4.4 for `ρ` and `j` gives a
   ℂ-algebra isomorphism `a : ℂ[T/(H⁰ ∩ T)] ≃ₐ[ℂ] Subalgebra.center ℂ (End I)` such
   that, for every `t ∈ T`, every unramified `ω` and every map
   `φ : I → π ⊗ ω`, the image `ψ_t` of the class of `t` satisfies
   `ψ_t ≫ φ = ω(t) • φ`. (Its support clause is not used.)
4. **The isomorphism e.** `e = rationalInertiaBlockCenterFromEnd G _ X a` (module
   `RationalBlockCenterAction`) is `a`, as a ring isomorphism, followed by the
   inverse of evaluation at `X`, given by
   [`rationalInertiaBlockCenterEquiv`](RationalBlockCenterReduction.md) (module
   `RationalBlockCenterReduction`). So the component of
   `e f` at `X` is `a f`, and by naturality `φ ≫ (e f)_Y = a f ≫ φ` for every
   object `Y` of the block and every `φ : I → Y`
   (`rationalInertiaBlockCenterFromEnd_comp`).
5. **Scalars.** `a` is ℂ-linear, so `a (c · 1) = c • 𝟙 I`. Hence
   `φ ≫ (e (c · 1))_Y = c • φ = φ ≫ (c • 𝟙 Y)` for every `φ : I → Y`, and
   `rationalInertiaBlock_hom_ext` (faithfulness of the Hom functor of `X`) gives
   `(e (c · 1))_Y = c • 𝟙 Y` (`rationalInertiaBlockCenterFromEnd_scalar`).
6. **Evaluation.** For `t ∈ T` and an unramified `ω` with the twist `π ⊗ ω` in the
   block, step 3 gives `φ ≫ (e [t])_{π⊗ω} = ψ_t ≫ φ = ω(t) • φ` for every
   `φ : I → π ⊗ ω`, and faithfulness of the Hom functor gives
   `(e [t])_{π⊗ω} = ω(t) • 𝟙` (`rationalInertiaBlockCenterFromEnd_scalar_action`).

## Correspondence with Renard

Renard interprets an element of Z[π] as a function on Irr(G)[π] through the
composite ℂ[T/⁰G] ≃ Z ≃ Z[π] of the Proposition of VI.4.4 and the isomorphism of
VI.4.5, and proves the Proposition by evaluating `z_{ψ_x}` on π ⊗ ω through the
action of ψ_x on Hom_{⁰G}(ρ, π ⊗ ω) by ω(x), (VI.4.4.5). The Lean proof follows the
same route, with End Π in place of A = H(N, ρ) and Hom_G(Π, π ⊗ ω) in place of
Hom_{⁰G}(ρ, π ⊗ ω) (the two are identified by Frobenius reciprocity): `e` is the
composite of the VI.4.4 isomorphism with the inverse of evaluation at Π, and the
evaluation property is deduced from the action of ψ_t on Hom_G(Π, π ⊗ ω) by
naturality and the faithfulness of Hom(Π, •). The summand `ρ` is the one supplied
by VI.3.2(i); the statement does not depend on it.

The proof uses cuspidality of `π` and the torus, cocharacter, root-system,
closedness and topological premises only through the VI.4.1 Theorem and the
Proposition of VI.4.4, which take them. No premise is added.
