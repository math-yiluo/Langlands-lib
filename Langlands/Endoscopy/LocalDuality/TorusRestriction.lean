import Langlands.Endoscopy.LocalDuality.ReductiveDuality

/-! # Restricting characters from a reductive group to a torus -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Representation Multiplicative
open scoped _root_.CategoryTheory.MonObj

universe u v w

/-- Pullback of invariant complex characters along an equivariant integral map. -/
def fixedDualPullback {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
    {N : Type w} [AddCommGroup N] {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    (f : IntertwiningMap ρ τ) : fixedDual τ →* fixedDual ρ where
  toFun κ := ⟨κ.val.comp f.toLinearMap.toAddMonoidHom.toMultiplicative, by
    intro σ x
    change κ.val (ofAdd (f (ρ σ x))) = κ.val (ofAdd (f x))
    rw [f.isIntertwining, κ.property σ]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

section Restriction

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
  (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)

/-- Passage from geometric cocharacters of the torus to the fundamental group
of the reductive group, using the given morphism. -/
def torusFundamentalMap : IntertwiningMap (torusAction F K T) (fundamentalGroupGalois F G K hG) :=
  let h := hT.isConnectedReductive_of_fieldSplitting
  let f : IntertwiningMap (fundamentalGroupGalois F T.toGrp K h) (fundamentalGroupGalois F G K hG) :=
    { toLinearMap := fundamentalGroupMap F K T.toGrp G h hG i
      isIntertwining' := fun σ => LinearMap.ext <|
        (algebraicFundamentalGroupMap F K T.toGrp G h hG
          (chosenChoice F T.toGrp h) (chosenChoice F G hG) i).2.2.1 σ }
  f.comp (torusToFundamental F K T hT)

/-- Map on fixed points from the dual centre to the dual torus. -/
def fixedCentreRestriction : fixedDual (fundamentalGroupGalois F G K hG) →*
    fixedDual (torusAction F K T) :=
  fixedDualPullback (torusFundamentalMap F K T hT G hG i)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The induced map on components is dual to the given map on local H¹. -/
def TorusRestrictionAt : Prop :=
  Continuous (fixedCentreRestriction F K T hT G hG i) ∧
  (IsMaximalTorus i → Function.Injective (fixedCentreRestriction F K T hT G hG i)) ∧
  ∃! p : Components (fundamentalGroupGalois F G K hG) →* Components (torusAction F K T),
    (∀ κ, p (component (fundamentalGroupGalois F G K hG) κ) =
      component (torusAction F K T) (fixedCentreRestriction F K T hT G hG i κ)) ∧
    ∀ d, IsReductiveClassMap F K G hG d →
      (letI := d.commGroup
       ∀ x y : TorusH1 F K T, schemeH1Map F K i (x * y) =
         schemeH1Map F K i x * schemeH1Map F K i y) ∧
      ∀ eT eG, IsTorusDuality F K T eT → IsReductiveDuality F K G hG d eG →
        ∀ (c : Components (fundamentalGroupGalois F G K hG)) (x : TorusH1 F K T),
          eT (p c) x = eG c (schemeH1Map F K i x)

end Restriction

/-- Restriction for all torus morphisms, in particular inclusions of regular
centralizers which are tori. -/
def TorusRestrictionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsQuasiSplit G) (i : T.toGrp ⟶ G),
    TorusDualityAt F K T ∧ ReductiveDualityAt F K G hG.isConnectedReductive ∧
      TorusRestrictionAt F K T hT G hG.isConnectedReductive i

/-- Reduction to the two dualities, the torus comparison and naturality of
the invariant. -/
def TorusRestrictionReductionStatement : Prop :=
  TorusDualityStatement.{u} → ReductiveDualityStatement.{u} → TorusFundamentalStatement.{u} →
    ReductiveInvariant.{u} → TorusRestrictionStatement.{u}

end Langlands.Endoscopy.LocalDuality
