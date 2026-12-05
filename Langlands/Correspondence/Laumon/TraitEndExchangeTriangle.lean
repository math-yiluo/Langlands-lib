import Langlands.Correspondence.Laumon.ChartModelConeExchange
import Langlands.Correspondence.Laumon.TraitEndIsomorphisms
import Langlands.Tactic.AbstractDefinitionalEquality
import Langlands.Tactic.ExactModProofs

/-!
# The exchange of vanishing-cycles triangles along an automorphism of the end trait

Let `g` be a chart endomorphism over `Spec ν` and `νs`, `νK`, `νΩ`, `τ` compatible extensions of
`ν`, let `h : StrictTraitGenericPointsWeaklyEtaleStatement` (the generic points of the strict target
trait are weakly étale, proved in the Library as `strictTraitGenericPointsWeaklyEtale`), which
provides the functorial cone of specialization `chartSpecializationCone Λ f h`, and assume that the
endomorphism `traitEndModelHom` of the nearby-cycles model of the strict chart is an isomorphism on
the total space and on the geometric generic fibre (the two `IsIso` hypotheses of
`exists_isTraitEndExchange`). By `TraitEndIsomorphisms` this holds when `g` is an isomorphism and
`ν`, `νs`, `νK`, `νΩ` are bijective. The exchange of cone triangles `chartModelConeTriangleHom` of
`ChartModelConeExchange` along it, with the input identification `traitEndInputIso`, transports to
the chosen vanishing-cycles triangles as an exchange `TraitEndExchange` satisfying
`IsTraitEndExchange` (`exists_isTraitEndExchange`). Its first two components are the special-fibre
pullback comparison followed by `L i^*` of `traitEndInputIso.hom`, and the nearby-cycles pullback
exchange followed by `Ψ` of `traitEndInputIso.hom`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

open Lean Meta Elab Tactic in
/-- Close the goal with a proof of a definitionally equal proposition; the conversion is checked
by the kernel with `pullbackSquareComparison` and `NearbyCyclesModel.Hom.pullbackExchange` as
parameters, so that they are not unfolded. -/
local elab "exact_opaque_comparison " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let proof ← Term.elabTerm e none
  Term.synthesizeSyntheticMVarsNoPostponing
  let proof ← instantiateMVars proof
  g.assign (← Langlands.Tactic.castWithOpaque
    #[``AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
      ``AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom.pullbackExchange] proof
    (← g.getType))
  replaceMainGoal []

open Lean Meta Elab Tactic in
/-- `pack_exists h := w, e` adds the hypothesis `h : ∃ x, Q x`, proved by `Exists.intro w e`, where
the motive `Q` abstracts the local variable `w` in the type of `e`. -/
local elab "pack_exists " n:ident " := " w:ident ", " e:term : tactic => withMainContext do
  let wv ← getFVarFromUserName w.getId
  let pf ← Term.elabTerm e none
  Term.synthesizeSyntheticMVarsNoPostponing
  let pf ← instantiateMVars pf
  let ty ← instantiateMVars (← inferType pf)
  let α ← inferType wv
  let motive ← mkLambdaFVars #[wv] ty
  let lvl ← getLevel α
  let val := mkAppN (mkConst ``Exists.intro [lvl]) #[α, motive, wv, pf]
  let newTy := mkApp2 (mkConst ``Exists [lvl]) α motive
  let (_, g) ← (← (← getMainGoal).assert n.getId newTy val).intro1P
  replaceMainGoal [g]

namespace Langlands.Henniart.Laumon

open Langlands.DerivedCone
open Langlands.CategoryTheory (FunctorialCone)

variable {k : Type u} [Field k] (ν : endRing k →+* endRing k)
  (νs : endStrictRing k →+* endStrictRing k)
  (νK : endUnramifiedField k →+* endUnramifiedField k)
  (νΩ : endGenericClosure k →+* endGenericClosure k)
  (τ : strictResidueRing k →+* strictResidueRing k)
  (hs : νs.comp (endStrictRingHom k) = (endStrictRingHom k).comp ν)
  (hK : νK.comp (endStrictRing k).subtype = (endStrictRing k).subtype.comp νs)
  (hΩ : νΩ.comp (algebraMap (endUnramifiedField k) (endGenericClosure k)) =
    (algebraMap (endUnramifiedField k) (endGenericClosure k)).comp νK)
  (hτ : τ.comp (strictResidue k) = (strictResidue k).comp νs)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k))) (g : X ⟶ X)
  (hg : g ≫ f = f ≫ Spec.map (CommRingCat.ofHom ν))
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))
  (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})

/-- The model endomorphism `traitEndModelHom` is the endomorphism `chartModelHom` of
`ChartModelConeExchange` built from its components. -/
theorem traitEndModelHom_eq_chartModelHom :
    traitEndModelHom ν νs νK νΩ τ hs hK hΩ hτ f g hg =
      chartModelHom (ι := endStrictRingHom k) f (traitEndStrictChart ν νs hs f g hg)
        (traitEndSpecial ν νs τ hs hτ f g hg)
        (traitEndGeometricGeneric ν νs νK νΩ hs hK hΩ f g hg)
        (traitEndGeometricGeneric_comm ν νs νK νΩ hs hK hΩ f g hg)
        (pullback.lift_fst _ _ _ : traitEndSpecial ν νs τ hs hτ f g hg ≫
          (traitNearbyModel (endStrictRingHom k) f).i =
            (traitNearbyModel (endStrictRingHom k) f).i ≫ traitEndStrictChart ν νs hs f g hg) :=
  rfl

set_option maxHeartbeats 400000 in
/-- **The exchange of vanishing-cycles triangles along an automorphism of the end trait.** Given
the weak-étaleness hypothesis `h : StrictTraitGenericPointsWeaklyEtaleStatement`, if the
endomorphism `g × Spec νs` of the strict chart and the induced endomorphism of the geometric
generic fibre are isomorphisms, there is an exchange of the chosen vanishing-cycles triangles with
the canonical first two components (the special-fibre pullback comparison followed by `L i^*` of
`traitEndInputIso.hom`, and the nearby-cycles pullback exchange followed by `Ψ` of
`traitEndInputIso.hom`) and an invertible third component, namely the transport through
`chartSpecializationCone Λ f h` of the third component of the exchange of cone triangles
`chartModelConeTriangleHom` along `traitEndModelHom` with the input identification
`traitEndInputIso`. -/
theorem exists_isTraitEndExchange
    [@IsIso Scheme _ (traitNearbyModel (endStrictRingHom k) f).total
      (traitNearbyModel (endStrictRingHom k) f).total (traitEndStrictChart ν νs hs f g hg)]
    [@IsIso Scheme _ (traitNearbyModel (endStrictRingHom k) f).generic
      (traitNearbyModel (endStrictRingHom k) f).generic
      (traitEndGeometricGeneric ν νs νK νΩ hs hK hΩ f g hg)] :
    ∃ t : TraitEndExchange ν νs τ hs hτ f g hg Λ B,
      IsTraitEndExchange ν νs νK νΩ τ hs hK hΩ hτ f g hg Λ B t ∧
        t.hom₃ = (chartSpecializationCone Λ f h).transportHom
          (chartVanishingTriangle_distinguished Λ f) (chartSpecializationCone Λ f h)
          (chartVanishingTriangle_distinguished Λ f) L((traitEndSpecial ν νs τ hs hτ f g hg)^*⟦Λ⟧)
          (chartModelConeTriangleHom (ι := endStrictRingHom k) Λ f
            (traitEndStrictChart ν νs hs f g hg) (traitEndSpecial ν νs τ hs hτ f g hg)
            (traitEndGeometricGeneric ν νs νK νΩ hs hK hΩ f g hg)
            (traitEndGeometricGeneric_comm ν νs νK νΩ hs hK hΩ f g hg)
            (pullback.lift_fst _ _ _ : traitEndSpecial ν νs τ hs hτ f g hg ≫
              (traitNearbyModel (endStrictRingHom k) f).i =
                (traitNearbyModel (endStrictRingHom k) f).i ≫ traitEndStrictChart ν νs hs f g hg) h
            (strictChartPullback Λ (endStrictRingHom k) f B)
            (strictChartPullback Λ (endStrictRingHom k) f (L((g)^*⟦Λ⟧).obj B))
            (traitEndInputIso ν νs hs f g hg Λ B)).hom₃ := by
  have key := exists_chartModelVanishingTriangleHom (ι := endStrictRingHom k) Λ f
    (traitEndStrictChart ν νs hs f g hg) (traitEndSpecial ν νs τ hs hτ f g hg)
    (traitEndGeometricGeneric ν νs νK νΩ hs hK hΩ f g hg)
    (traitEndGeometricGeneric_comm ν νs νK νΩ hs hK hΩ f g hg)
    (pullback.lift_fst _ _ _ : traitEndSpecial ν νs τ hs hτ f g hg ≫
      (traitNearbyModel (endStrictRingHom k) f).i =
        (traitNearbyModel (endStrictRingHom k) f).i ≫ traitEndStrictChart ν νs hs f g hg) h
    (strictChartPullback Λ (endStrictRingHom k) f B)
    (strictChartPullback Λ (endStrictRingHom k) f (L((g)^*⟦Λ⟧).obj B))
    (traitEndInputIso ν νs hs f g hg Λ B)
  obtain ⟨θ, h₁, h₂, h₃, h₄⟩ := key
  have e₁ : θ.hom₁ = (pullbackSquareComparison Λ
        (traitEndModelHom ν νs νK νΩ τ hs hK hΩ hτ f g hg).commSq_i).hom.app
        (strictChartPullback Λ (endStrictRingHom k) f B) ≫
      L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).map
        (traitEndInputIso ν νs hs f g hg Λ B).hom := by
    exact_opaque_comparison h₁
  have e₂ : θ.hom₂ = ((traitEndModelHom ν νs νK νΩ τ hs hK hΩ hτ f g hg).pullbackExchange Λ).app
        (strictChartPullback Λ (endStrictRingHom k) f B) ≫
      ((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).map
        (traitEndInputIso ν νs hs f g hg Λ B).hom := by
    exact_opaque_comparison h₂
  unfold IsTraitEndExchange TraitEndExchange
  pack_exists key' := θ, And.intro (And.intro e₁ (And.intro e₂ h₄)) h₃
  exact_mod_proofs key'

end Langlands.Henniart.Laumon
