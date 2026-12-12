import Langlands.Geometry.LambdaAdicCohomologyPullbackReduction
import Langlands.Geometry.LambdaAdicPointRealization

/-!
# Reducing the proper λ-adic comparison to a rational and an integral comparison

`ProperLambdaAdicComparisonStatement` compares `(lim_n Hⁱ(X, F_n)) ⊗ ℚ̄_ℓ` with the cohomology
of the derived pushforward of `ℚ̄_ℓ ⊗ᴸ lim_n F_n` on a proper scheme `X`. This module passes
through the integral cohomology `Hⁱ(X, N) = Γ(s, Hⁱ(Ra_{X,*} N))` of `N = lim_n F_n` over the
integral stage `𝒪_E`:

* `RationalPushforwardComparison`: `ℚ̄_ℓ ⊗_{𝒪_E} Hⁱ(X, N) ≅ Hⁱ(X, ℚ̄_ℓ ⊗ᴸ N)`, compatibly
  with pullback;
* `IntegralPushforwardComparison`: `lim_n Hⁱ(X, F_n) ≅ Hⁱ(X, lim_n F_n)` on proper `X`,
  compatibly with proper pullback.

`properLambdaAdicComparison_of_pushforwardComparisons` assembles them into a
`ProperLambdaAdicComparison`, and `properLambdaAdicComparisonReduction` proves
`ProperLambdaAdicComparisonReductionStatement`: the two statements imply
`ProperLambdaAdicComparisonStatement`.
-/

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleFrobeniusCorrespondenceLefschetz
open EtaleInverseImage EtaleTorsorTrace Langlands.Shimura.Coefficients

-- The same small-hom localization as in `LambdaAdicCohomologyPullbackReduction`.
attribute [local instance 30000] cohomologyPullbackReductionDerived

section Pushforward

variable {Ω : Type u} [Field Ω]

/-- The pullback along `g : Y ⟶ X` on derived pushforwards to the point, over an arbitrary
commutative condensed coefficient ring `Λ`, for a map `a : Lg^* K ⟶ K'`: the unit of
`Lg^* ⊣ Rg_*`, then `Rg_* a`, pushed to the point, followed by the composition isomorphism
`Ra_{X,*} Rg_* ≅ Ra_{Y,*}`. -/
noncomputable def derivedPushforwardPullbackOver
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X Y : SeparatedFiniteType Ω} (g : Y.base ⟶ X.base)
    {K : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X.base.left) Ab.{u + 1})
      (ProEtale.condensedRingObj Λ X.base.left))}
    {K' : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology Y.base.left) Ab.{u + 1})
      (ProEtale.condensedRingObj Λ Y.base.left))}
    (a : (upperStar Λ g.left).leftDerivedFunctor.obj K ⟶ K') :
    (lowerStar Λ (toPoint X.base).left).rightDerivedFunctor.obj K ⟶
      (lowerStar Λ (toPoint Y.base).left).rightDerivedFunctor.obj K' :=
  (lowerStar Λ (toPoint X.base).left).rightDerivedFunctor.map
      ((derivedUpperStarLowerStarAdjunction Λ g.left).unit.app K ≫
        (lowerStar Λ g.left).rightDerivedFunctor.map a) ≫
    (rightDerivedLowerStarComp Λ g.left (toPoint X.base).left).hom.app K' ≫
    (eqToIso (congrArg (fun h ↦ (lowerStar Λ h).rightDerivedFunctor)
      (left_comp_toPoint_left g))).hom.app K'

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K] (P : CoefficientPresentation ℓ 𝒪 K)

/-- The integral cohomology `Hⁱ(X, K) = Γ(s, Hⁱ(Ra_* K))` of a complex of integral module
objects on the pro-étale site of `X`, as a module over the integral stage. -/
noncomputable def integralPushforwardCohomology (X : SeparatedFiniteType Ω) (i : ℤ) :
    DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X.base.left) Ab.{u + 1})
      (integralRing P X.base.left)) ⥤
      ModuleCat.{u + 1} (Shrink.{u + 1} (PadicAlgCl.integers ℓ P.stage.1)) :=
  (lowerStar (Profinite.integersRingObj.{u} ℓ P.stage) (toPoint X.base).left).rightDerivedFunctor ⋙
    DerivedCategory.homologyFunctor _ i ⋙ pointSectionsIntegral ℓ Ω P.stage

/-- The pullback `Hⁱ(X, K) ⟶ Hⁱ(Y, K')` of integral cohomology along `g : Y ⟶ X` induced by
`a : Lg^* K ⟶ K'`. -/
noncomputable def integralPushforwardPullback {X Y : SeparatedFiniteType Ω} (g : Y.base ⟶ X.base)
    {K : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X.base.left) Ab.{u + 1})
      (integralRing P X.base.left))}
    {K' : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology Y.base.left) Ab.{u + 1})
      (integralRing P Y.base.left))}
    (a : (upperStar (Profinite.integersRingObj.{u} ℓ P.stage) g.left).leftDerivedFunctor.obj K ⟶ K')
    (i : ℤ) :
    (integralPushforwardCohomology P X i).obj K ⟶ (integralPushforwardCohomology P Y i).obj K' :=
  (DerivedCategory.homologyFunctor _ i ⋙ pointSectionsIntegral ℓ Ω P.stage).map
    (derivedPushforwardPullbackOver (Profinite.integersRingObj.{u} ℓ P.stage) g a)

end Pushforward

section AmbientPullback

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K) {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The integral part of `ambientPullbackMap`: derived pullback of a module object in degree
zero is its pullback, the pullback of a limit maps to the limit of the pullbacks, and the
levelwise comparison `integralLevelUpperStarIso`. -/
noncomputable def integralAmbientPullback (S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪) :
    (upperStar (Profinite.integersRingObj.{u} ℓ P.stage) f).leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj ((integralLimit P X).obj S)) ⟶
      (DerivedCategory.singleFunctor _ 0).obj ((integralLimit P Y).obj (S ⋙ inverseImage f 𝒪)) :=
  (singleUpperStarIso P f).hom.app ((integralLimit P X).obj S) ≫
    (DerivedCategory.singleFunctor _ 0).map
      (limit.post (S ⋙ integralLevel P X) (upperStar (Profinite.integersRingObj.{u} ℓ P.stage) f) ≫
        limMap (Functor.whiskerLeft S (integralLevelUpperStarIso P f).hom))

/-- `ambientPullbackMap` is the coefficient change of `integralAmbientPullback`, after the
commutation of derived pullback with the coefficient change. -/
theorem ambientPullbackMap_app (S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪) :
    (ambientPullbackMap P f).app S =
      (derivedUpperStarExtendScalarsIso P.condensedMap f).inv.app
          ((DerivedCategory.singleFunctor _ 0).obj ((integralLimit P X).obj S)) ≫
        (Mod.extendScalars (rationalizationMap P Y)).leftDerivedFunctor.map
          (integralAmbientPullback P f S) := by
  simp only [ambientPullbackMap, integralAmbientPullback, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map, Functor.map_comp]
  rfl

end AmbientPullback

section Statements

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K)
variable (Ω : Type u) [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

/-- The rational pullback map `Lg^* (ℚ̄_ℓ ⊗ᴸ N) ⟶ ℚ̄_ℓ ⊗ᴸ N'` induced by an integral map
`c : Lg^* N ⟶ N'`: the commutation of derived pullback with the coefficient change, followed
by the coefficient change of `c`. -/
noncomputable def rationalPullbackMap {X Y : Scheme.{u}} (g : Y ⟶ X)
    {N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (integralRing P X)}
    {N' : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (integralRing P Y)}
    (c : (upperStar (Profinite.integersRingObj.{u} ℓ P.stage) g).leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj N) ⟶ (DerivedCategory.singleFunctor _ 0).obj N') :
    (upperStar (Profinite.padicAlgClRingObj ℓ) g).leftDerivedFunctor.obj
        ((Mod.extendScalars (rationalizationMap P X)).leftDerivedFunctor.obj
          ((DerivedCategory.singleFunctor _ 0).obj N)) ⟶
      (Mod.extendScalars (rationalizationMap P Y)).leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj N') :=
  (derivedUpperStarExtendScalarsIso P.condensedMap g).inv.app
      ((DerivedCategory.singleFunctor _ 0).obj N) ≫
    (Mod.extendScalars (rationalizationMap P Y)).leftDerivedFunctor.map c

/-- **The rational comparison.** For module objects `N` over the integral stage `𝒪_E` on the
pro-étale site of `X`, the cohomology of the derived pushforward of `ℚ̄_ℓ ⊗ᴸ N` is the scalar
extension of the integral cohomology of the derived pushforward of `N`, compatibly with
pullback. -/
structure RationalPushforwardComparison where
  iso (X : SeparatedFiniteType Ω) (i : ℤ) :
    DerivedCategory.singleFunctor _ 0 ⋙ integralPushforwardCohomology P X i ⋙ stageExtend P ≅
      DerivedCategory.singleFunctor _ 0 ⋙
        (Mod.extendScalars (rationalizationMap P X.base.left)).leftDerivedFunctor ⋙
          pushforwardCohomology ℓ X i
  pullback {X Y : SeparatedFiniteType Ω} (g : Y.base ⟶ X.base) (i : ℤ)
    (N : Mod (Sheaf (Scheme.ProEt.topology X.base.left) Ab.{u + 1}) (integralRing P X.base.left))
    (N' : Mod (Sheaf (Scheme.ProEt.topology Y.base.left) Ab.{u + 1}) (integralRing P Y.base.left))
    (c : (upperStar (Profinite.integersRingObj.{u} ℓ P.stage) g.left).leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj N) ⟶ (DerivedCategory.singleFunctor _ 0).obj N') :
    (iso X i).hom.app N ≫ pushforwardPullback g (rationalPullbackMap P g.left c) i =
      (stageExtend P).map (integralPushforwardPullback P g c i) ≫ (iso Y i).hom.app N'

variable [IsLocalRing 𝒪]

/-- **The integral comparison.** On a proper scheme, the inverse limit of the étale cohomology
of the levels of a lisse system is the integral cohomology of the derived pushforward of the
limit of its pro-étale integral levels, compatibly with proper pullback. -/
structure IntegralPushforwardComparison (hL : PreservesLisse 𝒪) where
  iso (X : SeparatedFiniteType Ω) [IsProper X.base.hom] (i : ℕ) :
    ObjectProperty.ι (IsLisseReductionSystem (𝒪 := 𝒪) (X₀ := X.base.left)) ⋙
        (Functor.whiskeringRight _ _ _).obj (cohomology X.base.left 𝒪 i) ⋙ lim ⋙ stageLift P ≅
      ObjectProperty.ι (IsLisseReductionSystem (𝒪 := 𝒪) (X₀ := X.base.left)) ⋙
        integralLimit P X.base.left ⋙ DerivedCategory.singleFunctor _ 0 ⋙
          integralPushforwardCohomology P X i
  pullback {X Y : SeparatedFiniteType Ω} [IsProper X.base.hom] [IsProper Y.base.hom]
    (g : Y.base ⟶ X.base) [IsProper g.left] (i : ℕ) :
    letI := HasDerivedCategory.standard (ModuleSheaf X.base.left 𝒪)
    letI := HasDerivedCategory.standard (ModuleSheaf Y.base.left 𝒪)
    letI := HasDerivedCategory.standard (ModuleCat.{u} 𝒪)
    ∀ (S : LisseSystems 𝒪 X.base.left) (T : LisseSystems 𝒪 Y.base.left)
      (b : (systemPullback g.left (hL g.left)).obj S ⟶ T),
      (stageLift P).map (limMap (Functor.whiskerLeft S.obj (cohomologyPullback g.left 𝒪 i) ≫
          Functor.whiskerRight b.hom (cohomology Y.base.left 𝒪 i))) ≫ (iso Y i).hom.app T =
        (iso X i).hom.app S ≫
          integralPushforwardPullback P g
            (integralAmbientPullback P g.left S.obj ≫
              (DerivedCategory.singleFunctor _ 0).map ((integralLimit P Y.base.left).map b.hom)) i

variable {P Ω} {hL : PreservesLisse 𝒪}

/-- The comparison isomorphism assembled from the rational and the integral comparison and
`limStageBaseChangeIso`. -/
noncomputable def properComparisonIso (R : RationalPushforwardComparison P Ω)
    (I : IntegralPushforwardComparison P Ω hL) (X : SeparatedFiniteType Ω) [IsProper X.base.hom]
    (i : ℕ) :
    etaleCohomology P X.base.left i ≅
      ObjectProperty.ι (IsLisseReductionSystem (𝒪 := 𝒪) (X₀ := X.base.left)) ⋙
        ambientRealization P X.base.left ⋙ pushforwardCohomology ℓ X i :=
  Functor.isoWhiskerLeft
      (ObjectProperty.ι (IsLisseReductionSystem (𝒪 := 𝒪) (X₀ := X.base.left)) ⋙
        (Functor.whiskeringRight _ _ _).obj (cohomology X.base.left 𝒪 i))
      (limStageBaseChangeIso P).symm ≪≫
    Functor.isoWhiskerRight (I.iso X i) (stageExtend P) ≪≫
    Functor.isoWhiskerLeft
      (ObjectProperty.ι (IsLisseReductionSystem (𝒪 := 𝒪) (X₀ := X.base.left)) ⋙
        integralLimit P X.base.left) (R.iso X i)

omit [Fact (ringChar Ω).Prime] in
theorem properComparisonIso_hom_app (R : RationalPushforwardComparison P Ω)
    (I : IntegralPushforwardComparison P Ω hL) (X : SeparatedFiniteType Ω) [IsProper X.base.hom]
    (i : ℕ) (S : LisseSystems 𝒪 X.base.left) :
    (properComparisonIso R I X i).hom.app S =
      (limStageBaseChangeIso P).inv.app (S.obj ⋙ cohomology X.base.left 𝒪 i) ≫
        (stageExtend P).map ((I.iso X i).hom.app S) ≫
          (R.iso X i).hom.app ((integralLimit P X.base.left).obj S.obj) :=
  rfl

omit [Fact (ringChar Ω).Prime] in
set_option maxHeartbeats 1000000 in
/-- The rational and the integral comparison give the proper λ-adic comparison. -/
theorem properLambdaAdicComparison_of_pushforwardComparisons
    (R : RationalPushforwardComparison P Ω) (I : IntegralPushforwardComparison P Ω hL) :
    Nonempty (ProperLambdaAdicComparison P Ω hL) := by
  refine ⟨{ iso := fun X _ i ↦ properComparisonIso R I X i, pullback := ?_ }⟩
  intro X Y _ _ g _ i S T b
  have hI := I.pullback g i S T b
  have hR := R.pullback g i ((integralLimit P X.base.left).obj S.obj)
    ((integralLimit P Y.base.left).obj T.obj)
    (integralAmbientPullback P g.left S.obj ≫
      (DerivedCategory.singleFunctor _ 0).map ((integralLimit P Y.base.left).map b.hom))
  have hN := (limStageBaseChangeIso P).inv.naturality
    (Functor.whiskerLeft S.obj (cohomologyPullback g.left 𝒪 i) ≫
      Functor.whiskerRight b.hom (cohomology Y.base.left 𝒪 i))
  have hA : (ambientPullbackMap P g.left).app S.obj ≫ (ambientRealization P Y.base.left).map b.hom =
      rationalPullbackMap P g.left (integralAmbientPullback P g.left S.obj ≫
        (DerivedCategory.singleFunctor _ 0).map ((integralLimit P Y.base.left).map b.hom)) := by
    rw [ambientPullbackMap_app, rationalPullbackMap, Functor.map_comp, Category.assoc]
    rfl
  have hI' : (lim ⋙ stageBaseChange P).map (Functor.whiskerLeft S.obj
        (cohomologyPullback g.left 𝒪 i) ≫ Functor.whiskerRight b.hom (cohomology Y.base.left 𝒪 i)) ≫
        (stageExtend P).map ((I.iso Y i).hom.app T) =
      (stageExtend P).map ((I.iso X i).hom.app S) ≫
        (stageExtend P).map (integralPushforwardPullback P g (integralAmbientPullback P g.left S.obj ≫
          (DerivedCategory.singleFunctor _ 0).map ((integralLimit P Y.base.left).map b.hom)) i) := by
    rw [← Functor.map_comp, ← hI]
    exact (Functor.map_comp (stageExtend P) _ _).symm
  rw [properComparisonIso_hom_app, properComparisonIso_hom_app, ← Category.assoc, hN,
    Category.assoc, hA, Category.assoc, Category.assoc, hR]
  rw [← Category.assoc ((lim ⋙ stageBaseChange P).map _)]
  rw [hI']
  simp only [Category.assoc]

end Statements

/-- `RationalPushforwardComparison` over every separably closed field of positive
characteristic `p ≠ ℓ` and every coefficient presentation. -/
def RationalPushforwardComparisonStatement : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar Ω).Prime]
    [Fact (ringChar Ω ≠ ℓ)] (𝒪 K : Type u) [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
    (P : CoefficientPresentation ℓ 𝒪 K), Nonempty (RationalPushforwardComparison P Ω)

/-- `IntegralPushforwardComparison` in the setting of `ProperLambdaAdicComparisonStatement`. -/
def IntegralPushforwardComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    (𝒪 : Type u) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] [Finite (IsLocalRing.ResidueField 𝒪)]
    (K : Type u) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (ℓ : ℕ) [Fact ℓ.Prime], ℓ = ringChar (IsLocalRing.ResidueField 𝒪) →
  ∀ (hℓ : ringChar k ≠ ℓ),
  ∀ (P : CoefficientPresentation ℓ 𝒪 K),
    letI : Fact (ringChar Ω).Prime :=
      ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
    letI : Fact (ringChar Ω ≠ ℓ) :=
      ⟨Algebra.ringChar_eq k Ω ▸ hℓ⟩
    ∀ hL : PreservesLisse 𝒪, LevelUnitsIso P Ω → Nonempty (IntegralPushforwardComparison P Ω hL)

/-- The rational and the integral comparison statements give
`ProperLambdaAdicComparisonStatement`. -/
def ProperLambdaAdicComparisonReductionStatement : Prop :=
  RationalPushforwardComparisonStatement.{u} → IntegralPushforwardComparisonStatement.{u} →
    ProperLambdaAdicComparisonStatement.{u}

theorem properLambdaAdicComparisonReduction :
    ProperLambdaAdicComparisonReductionStatement.{u} := by
  intro hR hI k _ _ Ω _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ hℓ𝒪 hℓ P
  have : Fact (ringChar Ω).Prime := ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
  have : Fact (ringChar Ω ≠ ℓ) := ⟨Algebra.ringChar_eq k Ω ▸ hℓ⟩
  intro hL hU
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  obtain ⟨R⟩ := hR Ω ℓ 𝒪 K P
  obtain ⟨I⟩ := hI k Ω 𝒪 K ℓ hℓ𝒪 hℓ P hL hU
  exact properLambdaAdicComparison_of_pushforwardComparisons R I

end Langlands.Geometry.LambdaAdicRealization
