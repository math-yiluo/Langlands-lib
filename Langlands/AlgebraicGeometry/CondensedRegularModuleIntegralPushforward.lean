import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.GeometricFrobenius
import WeilConjectures.NumberTheory.Padics.IntegersModPowTransition
import WeilConjectures.SixFunctors.BaseChange.DerivedForget
import WeilConjectures.SixFunctors.Integral.Exact
import WeilConjectures.SixFunctors.ProEtale.Adic.LowerStarConstantBounded
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushIntegralDerivedPlus
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushPadicAlgClFlat
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelEquivalence

/-! # Acyclicity of the regular condensed module along an integral morphism -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.ProEtale

private abbrev EtaleAb (X : Scheme.{u}) := Sheaf X.smallEtaleTopology Ab.{u + 1}
private abbrev ProEtaleAb (X : Scheme.{u}) := Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}

section Integral

variable {X Y : Scheme.{u}} (g : X ⟶ Y) [IsIntegralHom g]

/-- The étale direct image along an integral morphism is right exact for abelian sheaves. -/
lemma preservesFiniteColimits_etaleLowerStar_ab_of_isIntegralHom :
    PreservesFiniteColimits (Etale.lowerStar Ab.{u + 1} g) := by
  let Z := ULift.{u + 1} ℤ
  let U := forget₂ (ModuleCat.{u + 1} Z) Ab.{u + 1}
  let F := sheafCompose X.smallEtaleTopology U
  let G := sheafCompose Y.smallEtaleTopology U
  let P := Etale.lowerStar Ab.{u + 1} g
  let P' := Etale.lowerStar (ModuleCat.{u + 1} Z) g
  have : PreservesFiniteColimits P' := Etale.preservesFiniteColimits_lowerStar_of_isIntegralHom Z g
  have : F.IsEquivalence := Etale.isEquivalence_sheafCompose_forget₂_uliftInt X
  have : G.IsEquivalence := Etale.isEquivalence_sheafCompose_forget₂_uliftInt Y
  have : PreservesFiniteColimits (F ⋙ P) :=
    preservesFiniteColimits_of_natIso (Etale.lowerStarCompForget₂Iso Z g)
  exact preservesFiniteColimits_of_natIso
    ((Functor.associator F.inv F P).symm ≪≫
      Functor.isoWhiskerRight F.asEquivalence.counitIso P ≪≫ Functor.leftUnitor P)

/-- The degree-zero calculation of the étale pushforward followed by pro-étale pullback. -/
private def etaleLowerStarSingleIso :
    DerivedCategory.Plus.singleFunctor (EtaleAb X) 0 ⋙
      (Etale.lowerStar Ab.{u + 1} g).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.ι ⋙ (comparisonUpperStar Ab.{u + 1} Y).mapDerivedCategory ≅
    (Etale.lowerStar Ab.{u + 1} g ⋙ comparisonUpperStar Ab.{u + 1} Y) ⋙
      DerivedCategory.singleFunctor (ProEtaleAb Y) 0 := by
  let P := Etale.lowerStar Ab.{u + 1} g
  let V := comparisonUpperStar Ab.{u + 1} Y
  let S := DerivedCategory.Plus.singleFunctor (EtaleAb X) 0
  let S' := DerivedCategory.Plus.singleFunctor (EtaleAb Y) 0
  let I := DerivedCategory.Plus.ι (C := EtaleAb Y)
  have : PreservesFiniteColimits P := preservesFiniteColimits_etaleLowerStar_ab_of_isIntegralHom g
  have : PreservesLimitsOfSize.{0, 0} P :=
    (Etale.upperStarLowerStarAdjunction Ab.{u + 1} g).rightAdjoint_preservesLimits
  have : PreservesFiniteLimits P := inferInstance
  let e : S ⋙ P.rightDerivedFunctorPlus ≅ P ⋙ S' :=
    Functor.isoWhiskerLeft S P.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus ≪≫
      P.mapDerivedCategoryPlusSingleFunctor 0
  exact (Functor.associator S _ _).symm ≪≫ Functor.isoWhiskerRight e (I ⋙ V.mapDerivedCategory) ≪≫
    Functor.associator P _ _ ≪≫ Functor.isoWhiskerLeft P
      ((Functor.associator S' I _).symm ≪≫
        Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso (EtaleAb Y) 0) _ ≪≫
        V.mapDerivedCategorySingleFunctor 0) ≪≫ (Functor.associator P V _).symm

end Integral

/-- A homotopy limit of a tower in degree zero with epimorphic transitions has no positive
cohomology on the pro-étale site. -/
private lemma isLE_zero_of_isHomotopyLimit_of_single {Y : Scheme.{u}}
    {B : ℕᵒᵖ ⥤ DerivedCategory (ProEtaleAb Y)} {c : Cone B} (hc : IsHomotopyLimit c)
    (A : ℕᵒᵖ ⥤ ProEtaleAb Y)
    (e : B ≅ A ⋙ DerivedCategory.singleFunctor (ProEtaleAb Y) 0)
    (hepi : ∀ n : ℕ, Epi (A.map (homOfLE n.le_succ).op)) : c.pt.IsLE 0 := by
  let S := DerivedCategory.singleFunctor (ProEtaleAb Y) 0
  let H := DerivedCategory.homologyFunctor (ProEtaleAb Y) 0
  let d := (Cone.postcompose e.hom).obj c
  have hd : IsHomotopyLimit d := hc.of_iso e d (Iso.refl _) (by intro n; simp [d])
  have hrange (n : ℕ) : (S.obj (A.obj (op n))).IsGE 0 ∧ (S.obj (A.obj (op n))).IsLE 0 := by
    dsimp only [S]
    exact ⟨inferInstance, inferInstance⟩
  refine (DerivedCategory.isGE_and_isLE_of_isHomotopyLimit hd 0 0
    hrange ?_ (fun _ _ hP t ht hG ↦
      epi_one_sub_of_epiπAppZeroOfEpi Scheme.ProEt.epi_π_app_zero_of_epi_ab hG hP t ht)).2
  intro n
  let e₀ : (A ⋙ S) ⋙ H ≅ A := Functor.associator A S H ≪≫
    Functor.isoWhiskerLeft A (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0) ≪≫
    Functor.rightUnitor A
  have := hepi n
  change Epi (((A ⋙ S) ⋙ H).map (homOfLE n.le_succ).op)
  rw [← NatIso.naturality_2 e₀ (homOfLE n.le_succ).op]
  infer_instance

open PadicAlgCl

variable {X Y : Scheme.{u}} (g : X ⟶ Y) [IsIntegralHom g] (ℓ : ℕ) [Fact ℓ.Prime]

private lemma rightAcyclic_lowerStar_integers_of_isIntegralHom (E : Type) [Field E]
    [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
    [FiniteDimensional ℚ_[ℓ] E] :
    letI := normedFieldOfAlgebra ℓ E
    (ProEtale.lowerStar Ab.{u + 1} g).rightAcyclic (continuousMapAbSheaf X (integers ℓ E)) := by
  let := normedFieldOfAlgebra ℓ E
  let τ := integersModPowTransition ℓ E
  let B := constantSheafTower X τ
  let P := Etale.lowerStar Ab.{u + 1} g
  let V := comparisonUpperStar Ab.{u + 1} Y
  have : PreservesFiniteColimits P := preservesFiniteColimits_etaleLowerStar_ab_of_isIntegralHom g
  have : P.PreservesEpimorphisms := inferInstance
  have hB (n : ℕ) : Epi (B.map (homOfLE n.le_succ).op) := by
    change Epi ((constantSheafTower X τ).map (homOfLE (n.le_add_right 1)).op)
    rw [constantSheafTower_map_succ]
    have : Epi (uliftAddHom.{u} (τ n)) := (AddCommGrpCat.epi_iff_surjective _).2
      (integersModPowULiftTransition_surjective ℓ E n)
    have : PreservesColimitsOfSize.{0, 0} (constantSheaf X.smallEtaleTopology Ab.{u + 1}) :=
      (constantSheafAdj X.smallEtaleTopology Ab.{u + 1}
        (Scheme.Etale.isTerminalMkId X)).leftAdjoint_preservesColimits
    exact (constantSheaf X.smallEtaleTopology Ab.{u + 1}).map_epi _
  have hC := isHomotopyLimit_comparisonUpperStar_rightDerivedLowerStar_constantSheafTower g ℓ E
  have hle := isLE_zero_of_isHomotopyLimit_of_single hC (B ⋙ P ⋙ V)
    (Functor.isoWhiskerLeft B (etaleLowerStarSingleIso g))
    (fun n ↦ by
      have := hB n
      exact V.map_epi (P.map (B.map (homOfLE n.le_succ).op)))
  intro q
  have hq : (0 : ℤ) < (↑(q + 1) : ℤ) := by omega
  exact (DerivedCategory.isZero_of_isLE _ 0 (q + 1 : ℕ) hq (hX := hle)).of_iso
    ((ProEtale.lowerStar Ab.{u + 1} g).homologyRightDerivedFunctorObjSingleFunctorIso
      (continuousMapAbSheaf X (integers ℓ E)) (q + 1)).symm

private lemma rightAcyclic_lowerStar_subfield_of_isIntegralHom (E : Type) [Field E]
    [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
    [FiniteDimensional ℚ_[ℓ] E] :
    letI := normedFieldOfAlgebra ℓ E
    (ProEtale.lowerStar Ab.{u + 1} g).rightAcyclic (continuousMapAbSheaf X E) := by
  let := normedFieldOfAlgebra ℓ E
  intro q
  have hc := isColimitRightDerivedLowerStarPadicSubfieldSheafCocone g ℓ E (q + 1)
  exact (IsZero.iff_id_eq_zero _).2 (hc.hom_ext fun _ ↦
    (rightAcyclic_lowerStar_integers_of_isIntegralHom g ℓ E q).eq_of_src _ _)

/-- The underlying abelian sheaf of the condensed coefficient ring is acyclic along an
integral morphism. -/
lemma rightAcyclic_lowerStar_condensedRingObj_of_isIntegralHom :
    (ProEtale.lowerStar Ab.{u + 1} g).rightAcyclic
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X) := by
  refine (ProEtale.lowerStar Ab.{u + 1} g).rightAcyclic.prop_of_iso
    (condensedRingObjIsoForgetAb ℓ X).symm ?_
  intro q
  have hc := isColimitRightDerivedLowerStarAdicConstantSheafCocone g ℓ (q + 1)
  exact (IsZero.iff_id_eq_zero _).2 (hc.hom_ext fun E ↦
    (rightAcyclic_lowerStar_subfield_of_isIntegralHom g ℓ E.1 q).eq_of_src _ _)

/-- The regular module of condensed `ℚ̄_ℓ` is pushforward acyclic along every integral
morphism of schemes. -/
def CondensedRegularModuleIntegralPushforwardAcyclicStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X Y : Scheme.{u}) (g : X ⟶ Y) [IsIntegralHom g],
    (g)_*⟦Profinite.padicAlgClRingObj ℓ⟧.rightAcyclic
      (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X))

/-- Proof of `CondensedRegularModuleIntegralPushforwardAcyclicStatement`. -/
theorem condensedRegularModuleIntegralPushforwardAcyclic :
    CondensedRegularModuleIntegralPushforwardAcyclicStatement.{u} := by
  intro ℓ _ X Y g _
  have : PreservesFiniteLimits (MonoidalCategory.tensorLeft
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)) :=
    preservesFiniteLimits_tensorLeft_padicAlgClRingObj X ℓ
  exact rightAcyclic_lowerStar_of_rightAcyclic_forget _ g
    (rightAcyclic_lowerStar_condensedRingObj_of_isIntegralHom g ℓ)

private lemma rightAcyclic_upperStar_regular
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X Y : Scheme.{u}} (p : X ⟶ Y)
    (h : (p)_*⟦Λ⟧.rightAcyclic (Mod.regular (condensedRingObj Λ X))) :
    (p)_*⟦Λ⟧.rightAcyclic ((p)^*⟦Λ⟧.obj (Mod.regular (condensedRingObj Λ Y))) :=
  ((p)_*⟦Λ⟧).rightAcyclic.prop_of_iso (upperStarObjRegularIso Λ p).symm h

/-- The pullback of a regular condensed `ℚ̄_ℓ`-module to the geometric fibre is acyclic for
the geometric-fibre projection. -/
theorem rightAcyclic_geometricFiber_regular {k : Type u} [Field k] {U : Scheme.{u}}
    (t : U ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime] :
    (t.geometricFiberProj)_*⟦Profinite.padicAlgClRingObj ℓ⟧.rightAcyclic
      ((t.geometricFiberProj)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj
        (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) U))) := by
  have hk : IsIntegralHom (Scheme.specAlgebraicClosure k).hom := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
    rw [IsIntegralHom.SpecMap_iff]
    exact Algebra.IsIntegral.isIntegral (R := k) (A := AlgebraicClosure k)
  have : IsIntegralHom t.geometricFiberProj :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom)
      (IsPullback.of_hasPullback t (Scheme.specAlgebraicClosure k).hom).flip hk
  exact rightAcyclic_upperStar_regular (Profinite.padicAlgClRingObj ℓ) t.geometricFiberProj
    (condensedRegularModuleIntegralPushforwardAcyclic ℓ _ _ t.geometricFiberProj)

end Langlands.ProEtale
