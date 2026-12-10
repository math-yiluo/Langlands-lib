import Langlands.Geometry.LambdaAdicLisseRanks
import WeilConjectures.AlgebraicGeometry.WContractibleAffineCover
import WeilConjectures.LinearAlgebra.Basis.ULiftPowQuotient
import WeilConjectures.SixFunctors.ProEtale.Comparison.LocallyFreeTowerWContractible

/-!
# Compatible trivializations of lisse reduction systems

Over a w-contractible affine chart of a level-zero trivializing étale scheme,
the pulled-back lisse system is the standard tower of free reductions.
-/

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory Limits Opposite IsLocalRing
open EtaleCoefficientUniverseLift EtaleDerivedSections
open EtaleFrobeniusCorrespondenceLefschetz EtalePullback

noncomputable section

variable {R : Type u} [CommRing R] [IsLocalRing R]

local instance : IsLocalRing (LiftRing R) :=
  let e : R ≃+* LiftRing R := ULift.ringEquiv.symm
  IsLocalRing.of_surjective' e.toRingHom e.surjective

/-- The constant tower of free reductions after changing coefficient universes. -/
def liftedQuotientTower (R : Type u) [CommRing R] [IsLocalRing R] (X : Scheme.{u}) (r : ℕ) :
    ℕᵒᵖ ⥤ Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} (LiftRing R)) :=
  let I := Ideal.uliftIdeal.{u + 1} (maximalIdeal R)
  Functor.ofOpSequence (X := fun n ↦ (constantSheaf (Scheme.ProEt.topology X) _).obj
    (ModuleCat.of (LiftRing R) (Fin r → LiftRing R ⧸ I ^ (n + 1)))) fun n ↦
      (constantSheaf _ _).map (ModuleCat.ofHom (I.powQuotientReduction r n))

private def quotientModelLiftIso (r n : ℕ) :
    (coefficientLift R).obj (ModuleCat.of R (Fin r → R ⧸ maximalIdeal R ^ (n + 1))) ≅
      ModuleCat.of (LiftRing R)
        (Fin r → LiftRing R ⧸ (Ideal.uliftIdeal.{u + 1} (maximalIdeal R)) ^ (n + 1)) := by
  let J := maximalIdeal R
  let I := Ideal.uliftIdeal.{u + 1} J
  let e := Ideal.quotientEquiv (I ^ (n + 1)) (J ^ (n + 1))
    (ULift.ringEquiv : LiftRing R ≃+* R) (J.uliftIdeal_pow_map (n + 1))
  let f : (Fin r → LiftRing R ⧸ I ^ (n + 1)) ≃ₗ[LiftRing R]
      (coefficientLift R).obj (ModuleCat.of R (Fin r → R ⧸ J ^ (n + 1))) :=
    { toAddEquiv := (AddEquiv.piCongrRight fun _ ↦ e.toAddEquiv).trans AddEquiv.ulift.symm
      map_smul' := fun a x ↦ by
        change ULift.up (fun i ↦ e (a • x i)) = ULift.up (fun i ↦ a.down • e (x i))
        congr 1
        funext i
        change e (Ideal.Quotient.mk _ a * x i) = Ideal.Quotient.mk _ a.down * e (x i)
        rw [map_mul]
        rfl }
  exact f.symm.toModuleIso

private def restrictionLiftIso {V X : Scheme.{u}} (v : V ⟶ X) [Etale v] :
    restriction v (ModuleCat.{u} R) ⋙ sheafLift R V ≅
      sheafLift R X ⋙ Etale.upperStar (ModuleCat.{u + 1} (LiftRing R)) v :=
  Functor.isoWhiskerRight (EtaleInverseImage.inverseImageIsoRestriction v R).symm _ ≪≫
    inverseImageLiftUpperStarIso R v

/-- Compatible trivialization on a w-contractible affine above a level-zero chart. -/
theorem lisseChart_nonempty_iso_liftedQuotientTower {X V : Scheme.{u}}
    {L : ℕᵒᵖ ⥤ ModuleSheaf X R} (hL : IsLisseReductionSystem L)
    (v : V ⟶ X) [Etale v] (r : ℕ)
    (e₀ : (restriction v (ModuleCat.{u} R)).obj (L.obj (op 0)) ≅
      (constantSheaf V.smallEtaleTopology (ModuleCat.{u} R)).obj
        (ModuleCat.of R (Fin r → R ⧸ maximalIdeal R ^ (0 + 1))))
    (W : V.ProEt) {D : CommRingCat.{u}} [IsWContractibleRing D] (eW : W.left ≅ Spec D) :
    Nonempty (L ⋙ sheafLift R X ⋙
        ProEtale.comparisonUpperStar (ModuleCat.{u + 1} (LiftRing R)) X ⋙
        ProEtale.upperStar (ModuleCat.{u + 1} (LiftRing R)) (W.hom ≫ v) ≅
      liftedQuotientTower R W.left r) := by
  classical
  let A := ModuleCat.{u + 1} (LiftRing R)
  let T := L ⋙ sheafLift R X ⋙ Etale.upperStar A v
  have hT (n : ℕ) : Epi (T.map (homOfLE (n.le_add_right 1)).op) := by
    have := lisseTransition_epi hL n
    change Epi ((sheafLift R X ⋙ Etale.upperStar A v).map (L.map (homOfLE n.le_succ).op))
    infer_instance
  have htriv (n : ℕ) : ∃ (ι : Type u) (U : ι → Scheme.{u}) (s : ∀ i, U i ⟶ V),
      (∀ i, Etale (s i)) ∧ (∀ y, ∃ i, y ∈ Set.range (s i)) ∧
      ∀ i, Nonempty ((Etale.upperStar A (s i)).obj (T.obj (op n)) ≅
        (constantSheaf (U i).smallEtaleTopology A).obj
          (ModuleCat.of (LiftRing R)
            (Fin r → LiftRing R ⧸ (Ideal.uliftIdeal.{u + 1} (maximalIdeal R)) ^ (n + 1)))) := by
    choose U hU hModel using lisseRestriction_uniformRank hL v r e₀ n
    refine ⟨V, fun y ↦ (U y).left, fun y ↦ (U y).hom, fun y ↦ (U y).prop,
      fun y ↦ ⟨y, hU y⟩, ?_⟩
    intro y
    have : Etale (U y).hom := (U y).prop
    obtain ⟨e⟩ := hModel y
    refine ⟨(Etale.upperStar A (U y).hom).mapIso ((restrictionLiftIso v).symm.app _) ≪≫
      (restrictionLiftIso (U y).hom).symm.app _ ≪≫ (sheafLift R (U y).left).mapIso e ≪≫
      (constantCommuteCompose (U y).left.smallEtaleTopology (coefficientLift R)).app _ ≪≫
      (constantSheaf (U y).left.smallEtaleTopology A).mapIso (quotientModelLiftIso r n)⟩
  let I := Ideal.uliftIdeal.{u + 1} (maximalIdeal R)
  have hI : I ≠ ⊤ := by
    intro h
    have hmap := Ideal.uliftIdeal_pow_map.{u + 1} (maximalIdeal R) 1
    change maximalIdeal R ^ 1 = (I ^ 1).map (ULift.ringEquiv : LiftRing R ≃+* R) at hmap
    rw [pow_one, pow_one, h, Ideal.map_top] at hmap
    exact (maximalIdeal.isMaximal R).ne_top hmap
  obtain ⟨e⟩ := ProEtale.nonempty_iso_powQuotientTower_upperStar_comparisonUpperStar
    I hI r T hT htriv W eW
  exact ⟨Functor.isoWhiskerLeft (L ⋙ sheafLift R X)
    ((Functor.isoWhiskerLeft (ProEtale.comparisonUpperStar A X)
      (ProEtale.upperStarComp A W.hom v)) ≪≫
      Functor.isoWhiskerRight (ProEtale.comparisonUpperStarCompUpperStarIso A v)
        (ProEtale.upperStar A W.hom)) ≪≫ e⟩

/-- A pro-étale cover on which a lisse system is the standard tower in a fixed rank
on each member. -/
theorem exists_lisseChart_towerCover {X : Scheme.{u}} {L : ℕᵒᵖ ⥤ ModuleSheaf X R}
    (hL : IsLisseReductionSystem L) :
    ∃ C : Scheme.Cover.{u} Scheme.proetalePrecoverage X, ∀ i : C.I₀,
      ∃ r : ℕ, Nonempty (L ⋙ sheafLift R X ⋙
          ProEtale.comparisonUpperStar (ModuleCat.{u + 1} (LiftRing R)) X ⋙
          ProEtale.upperStar (ModuleCat.{u + 1} (LiftRing R)) (C.f i) ≅
        liftedQuotientTower R (C.X i) r) := by
  classical
  choose V r hV hModel using hL.1 0
  let C₀ : Scheme.Cover.{u} Scheme.etalePrecoverage X :=
    { I₀ := X
      X := fun x ↦ (V x).left
      f := fun x ↦ (V x).hom
      mem₀ := (Scheme.ofArrows_mem_precoverage_iff _).mpr
        ⟨fun x ↦ ⟨x, hV x⟩, fun x ↦ (V x).prop⟩ }
  let C := C₀.weaken Scheme.etalePrecoverage_le_proetalePrecoverage
  have hcharts (x : C.I₀) :
      ∃ B : Scheme.Cover.{u} Scheme.proetalePrecoverage (C.X x), ∀ j : B.I₀,
        Nonempty (L ⋙ sheafLift R X ⋙
            ProEtale.comparisonUpperStar (ModuleCat.{u + 1} (LiftRing R)) X ⋙
            ProEtale.upperStar (ModuleCat.{u + 1} (LiftRing R)) (B.f j ≫ C.f x) ≅
          liftedQuotientTower R (B.X j) (r x)) := by
    let Y := C.X x
    obtain ⟨ι, W, f, hW, hAff⟩ :=
      Scheme.ProEt.exists_wContractible_affine_cover Y (Scheme.ProEt.mk (𝟙 Y))
    rw [Scheme.ProEt.precoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hW
    let B : Scheme.Cover.{u} Scheme.proetalePrecoverage Y :=
      { I₀ := ι, X := fun j ↦ (W j).left, f := fun j ↦ (f j).left, mem₀ := hW }
    refine ⟨B, fun j ↦ ?_⟩
    have : Etale (C.f x) := (V x).prop
    obtain ⟨D, hD, eD, -⟩ := hAff j
    have : IsWContractibleRing D := hD
    obtain ⟨e₀⟩ := hModel x
    have hcomp : B.f j = (W j).hom := by
      simpa [B] using (f j).w
    rw [hcomp]
    exact lisseChart_nonempty_iso_liftedQuotientTower hL (C.f x) (r x) e₀ (W j) eD.symm
  choose B hB using hcharts
  exact ⟨C.bind B, fun ⟨x, j⟩ ↦ ⟨r x, hB x j⟩⟩

end

end Langlands.Geometry.LambdaAdicRealization
