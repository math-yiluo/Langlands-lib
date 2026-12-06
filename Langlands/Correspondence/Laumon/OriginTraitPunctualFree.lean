import Langlands.Correspondence.Laumon.CohomologySheafWeilVanishing
import Langlands.Correspondence.Laumon.FourierEndZeroExtension
import Langlands.Correspondence.Laumon.EndChartEtale
import Langlands.Correspondence.Laumon.FourierZeroExtensionReductionProof
import WeilConjectures.DeligneLaumon.AffineLine.DirectImageUnit
import WeilConjectures.CategoryTheory.Adjunction.ExchangeTransport
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.WeaklyEtaleBaseChange

/-! # The restriction unit for the degree −1 cohomology on the origin trait -/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 1000] IsSeparated.isSeparated_of_mono
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

private theorem mono_unit_of_mono_into_rightAdjoint {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {F : C} {N : D} (f : F ⟶ R.obj N) (hf : Mono f) :
    Mono (adj.unit.app F) := by
  have h := (adj.homEquiv_unit _ _ ((adj.homEquiv F N).symm f)).symm
  rw [Equiv.apply_symm_apply] at h
  exact mono_of_mono_fac h

private theorem mono_map_unit_iff {C C' D D' : Type*} [Category* C] [Category* C']
    [Category* D] [Category* D'] {L : C ⥤ D} {R : D ⥤ C} {L' : C' ⥤ D'} {R' : D' ⥤ C'}
    {P : C ⥤ C'} {P' : D ⥤ D'} (adj : L ⊣ R) (adj' : L' ⊣ R')
    (e : P ⋙ L' ≅ L ⋙ P') [IsIso (Adjunction.exchangeRight adj adj' e)] (F : C) :
    Mono (P.map (adj.unit.app F)) ↔ Mono (adj'.unit.app (P.obj F)) := by
  have h := Adjunction.map_unit_comp_exchangeRight_app adj adj' e F
  exact (mono_comp_iff_of_mono _ ((Adjunction.exchangeRight adj adj' e).app _)).symm.trans
    ((Iff.of_eq (congrArg Mono h)).trans (mono_comp_iff_of_mono _ (R'.map (e.hom.app F))))

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "MΛ[" X "]" => Mod (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X)

private theorem mono_unit_pullback_iff {U' U X' X : Scheme.{u}} {p' : U' ⟶ U} {j' : U' ⟶ X'}
    {j : U ⟶ X} {p : X' ⟶ X} (sq : IsPullback p' j' j p) [WeaklyEtale p] [WeaklyEtale p']
    (F : MΛ[X]) :
    Mono ((p)^*⟦Λ⟧.map ((upperStarLowerStarAdjunction Λ j).unit.app F)) ↔
      Mono ((upperStarLowerStarAdjunction Λ j').unit.app ((p)^*⟦Λ⟧.obj F)) := by
  have := isIso_lowerStarBaseChange_of_isPullback Λ sq
  exact @mono_map_unit_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (upperStarLowerStarAdjunction Λ j) (upperStarLowerStarAdjunction Λ j')
    (upperStarSquareComparison Λ sq.toCommSq) this F

private theorem mono_unit_of_mono_unit_in_square {U' U X' X : Scheme.{u}}
    {p' : U' ⟶ U} {j' : U' ⟶ X'} {j : U ⟶ X} {p : X' ⟶ X}
    (sq : CommSq p' j' j p) [WeaklyEtale p] [Surjective p] [QuasiCompact p] (F : MΛ[X])
    (h : Mono ((upperStarLowerStarAdjunction Λ j').unit.app ((p)^*⟦Λ⟧.obj F))) :
    Mono ((upperStarLowerStarAdjunction Λ j).unit.app F) := by
  let F' := (p)^*⟦Λ⟧.obj F
  let N := (j')^*⟦Λ⟧.obj F'
  let i := (upperStarLowerStarAdjunction Λ p).unit.app F
  let i' := (upperStarLowerStarAdjunction Λ j').unit.app F'
  let e := (lowerStarComp Λ j' p).app N ≪≫
    eqToIso (congrArg (fun m : U' ⟶ X => (m)_*⟦Λ⟧.obj N) sq.w.symm) ≪≫
    (lowerStarComp Λ p' j).symm.app N
  let f : F ⟶ (j)_*⟦Λ⟧.obj ((p')_*⟦Λ⟧.obj N) := i ≫ (p)_*⟦Λ⟧.map i' ≫ e.hom
  have hi : Mono i := (upperStarLowerStarAdjunction Λ p).unit_mono_of_L_faithful F
  have hi' : Mono ((p)_*⟦Λ⟧.map i') :=
    @Functor.map_mono _ _ _ _ (p)_*⟦Λ⟧ inferInstance _ _ i' h
  have hf : Mono f := by
    dsimp only [f]
    infer_instance
  exact mono_unit_of_mono_into_rightAdjoint (upperStarLowerStarAdjunction Λ j) f hf

private theorem mono_condensedUnit_of_mono_adicUnit {U X : Scheme.{u}} (a : U ⟶ X)
    {H : AdicSheaf ℓ X} {F : MΛ[X]} (e : (adicSheafEquivCondensedMod ℓ X).functor.obj H ≅ F)
    (h : Mono ((adicUpperStarLowerStarAdjunction ℓ a).unit.app H)) :
    Mono ((upperStarLowerStarAdjunction Λ a).unit.app F) := by
  let E := adicSheafEquivCondensedMod ℓ X
  let i := (adicUpperStarLowerStarAdjunction ℓ a).unit.app H
  let d := (adicLowerStarCompCondensedModIso ℓ a).app ((a)^*ᵃ[ℓ].obj H)
  let f := e.inv ≫ E.functor.map i ≫ d.hom
  have hi : Mono (E.functor.map i) := @Functor.map_mono _ _ _ _ E.functor inferInstance _ _ i h
  have hf : Mono f := by
    dsimp only [f]
    infer_instance
  exact mono_unit_of_mono_into_rightAdjoint (upperStarLowerStarAdjunction Λ a) f hf

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]

private theorem mono_adicUnit_of_mono_WeilUnit {U X : Scheme.{u}} [U.Over (Spec (.of k))]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] (a : U ⟶ X)
    [a.IsOver (Spec (.of k))] [LocallyOfFiniteType a] [QuasiCompact a] [QuasiSeparated a]
    (H : WeilSheaf k ℓ X)
    (h : Mono ((WeilSheaf.upperStarLowerStarAdjunction (k₀ := k) (l := ℓ) a).unit.app H)) :
    Mono ((adicUpperStarLowerStarAdjunction ℓ
      (Scheme.Hom.geometricFiberMap a (comp_over a (Spec (.of k))))).unit.app H.obj.carrier) := by
  let i := (WeilSheaf.upperStarLowerStarAdjunction (k₀ := k) (l := ℓ) a).unit.app H
  let I := (WeilSheaf.objectProperty k ℓ X).ι
  let G := Endofunctor.IsoAlgebra.forget (WeilSheaf.frobeniusPullback k ℓ X)
  have hI : I.PreservesMonomorphisms := WeilSheaf.preservesMonomorphisms_ι_objectProperty
  have hG : G.PreservesMonomorphisms := WeilSheaf.preservesMonomorphisms_forget_frobeniusPullback
  have hi : Mono (I.map i) := @Functor.map_mono _ _ _ _ I hI _ _ i h
  rw [← WeilSheaf.upperStarLowerStarAdjunction_unit_app_hom_hom_f a H]
  exact @Functor.map_mono _ _ _ _ G hG _ _ (I.map i) hi

omit [Fact (ringChar k ≠ ℓ)] in
private theorem mono_unit_of_mono_geometricUnit {U X : Scheme.{u}}
    {bU : U ⟶ Spec (.of k)} {x : X ⟶ Spec (.of k)} (a : U ⟶ X) (w : a ≫ x = bU) (F : MΛ[X])
    (h : Mono ((upperStarLowerStarAdjunction Λ
      (Scheme.Hom.geometricFiberMap (f := bU) (g := x) a w)).unit.app
      ((x.geometricFiberProj)^*⟦Λ⟧.obj F))) :
    Mono ((upperStarLowerStarAdjunction Λ a).unit.app F) := by
  have sq := (Scheme.Hom.isPullback_geometricFiberMap (f := bU) (g := x) a w).flip.toCommSq
  exact @mono_unit_of_mono_unit_in_square ℓ _ bU.geometricFiber U x.geometricFiber X
    bU.geometricFiberProj (Scheme.Hom.geometricFiberMap (f := bU) (g := x) a w) a x.geometricFiberProj sq
    (Scheme.Hom.weaklyEtale_geometricFiberProj x) (Scheme.Hom.surjective_geometricFiberProj x)
    (Scheme.Hom.quasiCompact_geometricFiberProj x) F h

private theorem mono_linePuncturedUnit_of_no_punctual (F : MΛ[affineLine k])
    (H : WeilSheaf k ℓ (affineLine k))
    (e : (adicSheafEquivCondensedMod ℓ
      (affineLine k ↘ Spec (.of k)).geometricFiber).functor.obj H.obj.carrier ≅
      ((affineLine k ↘ Spec (.of k)).geometricFiberProj)^*⟦Λ⟧.obj F)
    (hH : ∀ (G : WeilSheaf k ℓ (affineLine k)) (i : G ⟶ H), Mono i →
      G.support.Finite → IsZero G) :
    Mono ((upperStarLowerStarAdjunction Λ (gmOpen k).ι).unit.app F) := by
  let U := gmOpen k
  let a := U.ι
  let : (U : Scheme).Over (Spec (.of k)) := ⟨gmStructure k⟩
  let : a.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : LocallyOfFiniteType ((U : Scheme) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (gmStructure k))
  have : IsDominant a := by
    obtain ⟨x⟩ : Nonempty U := gmOpen_nonempty_points k
    refine ⟨?_⟩
    change DenseRange U.ι
    rw [DenseRange, Scheme.Opens.range_ι]
    exact U.isOpen.dense ⟨x.val, x.property⟩
  let w := comp_over a (Spec (.of k))
  exact mono_unit_of_mono_geometricUnit ℓ a w F
    (mono_condensedUnit_of_mono_adicUnit ℓ (Scheme.Hom.geometricFiberMap a w) e
      (mono_adicUnit_of_mono_WeilUnit ℓ a H (WeilSheaf.mono_unit_app a hH)))

private def condensedIsoOfAdicPullback {U X : Scheme.{u}} (p : U ⟶ X)
    {H : AdicSheaf ℓ U} {F : MΛ[X]}
    (e : H ≅ (p)^*ᵃ[ℓ].obj ((adicSheafEquivCondensedMod ℓ X).inverse.obj F)) :
    (adicSheafEquivCondensedMod ℓ U).functor.obj H ≅ (p)^*⟦Λ⟧.obj F :=
  let E := adicSheafEquivCondensedMod ℓ U
  E.functor.mapIso (e ≪≫ (upperStarCondensedModInverseIso ℓ p).symm.app F) ≪≫ E.counitIso.app _

private def weilLineHomology (K : Dᵇc(affineLine k)⟦Λ⟧) : WeilSheaf k ℓ (affineLine k) :=
  (WeilComplex.homologySheaf (-1 : ℤ)).obj ((weilRealization k ℓ (fourierLine k)).obj K)

private def weilLineHomologyAdicCarrierIso (K : Dᵇc(affineLine k)⟦Λ⟧) :
    (weilLineHomology ℓ K).obj.carrier ≅
      ((affineLine k ↘ Spec (.of k)).geometricFiberProj)^*ᵃ[ℓ].obj
        (curveCohomologySheaf ℓ (fourierLine k).left K (-1)) :=
  weilRealizationHomologySheafCarrierIso k ℓ (fourierLine k) K (-1)

private def weilLineHomologyCondensedCarrierIso (K : Dᵇc(affineLine k)⟦Λ⟧) :
    (adicSheafEquivCondensedMod ℓ (affineLine k ↘ Spec (.of k)).geometricFiber).functor.obj
      (weilLineHomology ℓ K).obj.carrier ≅
      ((affineLine k ↘ Spec (.of k)).geometricFiberProj)^*⟦Λ⟧.obj
        ((DerivedCategory.homologyFunctor MΛ[affineLine k] (-1)).obj K.obj) :=
  condensedIsoOfAdicPullback ℓ _ (weilLineHomologyAdicCarrierIso ℓ K)

private theorem weilLineHomology_no_punctual (K : Dᵇc(affineLine k)⟦Λ⟧)
    (hK : WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) :
    ∀ (G : WeilSheaf k ℓ (affineLine k)) (i : G ⟶ weilLineHomology ℓ K), Mono i →
      G.support.Finite → IsZero G :=
  hK.2.2

private theorem mono_linePuncturedUnit
    (K : Dᵇc(affineLine k)⟦Λ⟧)
    (hK : WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) :
    Mono ((upperStarLowerStarAdjunction Λ (gmOpen k).ι).unit.app
      ((DerivedCategory.homologyFunctor MΛ[affineLine k] (-1)).obj K.obj)) := by
  let F : MΛ[affineLine k] := (DerivedCategory.homologyFunctor MΛ[affineLine k] (-1)).obj K.obj
  exact mono_linePuncturedUnit_of_no_punctual ℓ F (weilLineHomology ℓ K)
    (weilLineHomologyCondensedCarrierIso ℓ K) (weilLineHomology_no_punctual ℓ K hK)

private theorem mono_originTraitGenericUnit_aux
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hK : WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) :
    Mono ((upperStarLowerStarAdjunction Λ (puncturedEndToTrait k .zero)).unit.app
      ((endTraitToChart k .zero)^*⟦Λ⟧.obj
        ((DerivedCategory.homologyFunctor MΛ[affineLine k] (-1)).obj K.obj))) := by
  have := weaklyEtale_endTraitToChart k .zero
  have : WeaklyEtale (puncturedEndToGm k .zero) :=
    MorphismProperty.of_isPullback (isPullback_puncturedEndToGm_zero k).flip inferInstance
  let F : MΛ[affineLine k] := (DerivedCategory.homologyFunctor MΛ[affineLine k] (-1)).obj K.obj
  have : Mono ((upperStarLowerStarAdjunction Λ (gmOpen k).ι).unit.app F) :=
    mono_linePuncturedUnit ℓ K hK
  exact (mono_unit_pullback_iff ℓ (isPullback_puncturedEndToGm_zero k) _).mp
    ((endTraitToChart k .zero)^*⟦Λ⟧.map_mono _)

/-- The degree `−1` cohomology sheaf of a perverse complex, pulled back to the origin trait,
embeds via the unit into the direct image of its restriction to the generic point. -/
def OriginTraitGenericUnitMonicity : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj l⟧),
    WeilComplex.IsCurvePerverse ((weilRealization k l (fourierLine k)).obj K) →
      Mono ((upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj l)
        (puncturedEndToTrait k .zero)).unit.app
        ((endTraitToChart k .zero)^*⟦Profinite.padicAlgClRingObj l⟧.obj
          ((DerivedCategory.homologyFunctor
            (Mod (Sheaf (Scheme.ProEt.topology (affineLine k)) Ab)
              (condensedRingObj (Profinite.padicAlgClRingObj l) (affineLine k))) (-1)).obj K.obj)))

/-- The absence of punctual subsheaves in the perverse heart gives
`OriginTraitGenericUnitMonicity`. -/
theorem mono_originTraitGenericUnit : OriginTraitGenericUnitMonicity.{u} :=
  fun _ _ _ l _ _ K hK ↦ mono_originTraitGenericUnit_aux l K hK

end Langlands.Henniart.Laumon
