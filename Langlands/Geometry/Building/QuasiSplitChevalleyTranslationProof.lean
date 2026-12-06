import Langlands.Geometry.Building.QuasiSplitChevalleyTranslationStatement
import Langlands.Geometry.Building.ChevalleyAlignedPinningParameters
import Langlands.FieldTheory.FiniteGaloisCompositeTower
import Langlands.GroupScheme.GaloisPointTransitivity

/-! # The adjoint-torus translation criterion for Chevalley points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.FieldTheory
open Langlands.GroupScheme.StarActionFiniteStage

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open QuasiSplitAdjointTorusLattice

section SplittingTower

variable {k K L : Type u} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  [Normal k K] [Algebra.IsAlgebraic K L]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (P : GaloisCompatiblePinningData k K G)

local notation "P_L" => P.extendSplittingField (L := L)
local notation "i_L" => P.extendedSimpleEquiv (L := L)
local notation "b_K" => algebraBaseMap k K
local notation "b_L" => algebraBaseMap k L
local notation "b_KL" => algebraBaseMap K L

private theorem extendedSimpleChar (a : P.pinning.base.support) :
    characterTowerEquiv k K L P.torus (simpleChar P_L (i_L a)) =
      characterLattice.baseChange b_KL ((CommGroupScheme.baseChange b_K).obj P.torus)
        (simpleChar P a) := by
  let e := torusTowerIso k K L P.torus
  let F := CommGroupScheme.baseChange b_KL
  change e.inv ≫ (F.mapIso P.torusIso ≪≫ e.symm).inv ≫
      characterLattice.baseChange b_KL P.pinning.torus (P.pinning.rootDatum.root a) =
    characterLattice.baseChange b_KL ((CommGroupScheme.baseChange b_K).obj P.torus)
      (P.torusIso.inv ≫ P.pinning.rootDatum.root a)
  simp only [F, characterLattice.baseChange_precomp, Iso.trans_inv, Iso.symm_inv,
    Functor.mapIso_inv, Category.assoc, Iso.inv_hom_id_assoc]

private theorem simpleRestriction_extendSplittingField
    {v : Valuation k (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData v G)
    (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (a : P.pinning.base.support) :
    simpleRestriction B P hj a = simpleRestriction B P_L hj (i_L a) := by
  apply (characterLattice.baseChangeEquiv b_L B.S B.isMaximalSplitTorus.isSplitSubtorus.1).injective
  apply (characterTowerEquiv k K L B.S).injective
  change characterTowerEquiv k K L B.S (characterLattice.baseChange b_L B.S _) =
    characterTowerEquiv k K L B.S (characterLattice.baseChange b_L B.S _)
  calc
    _ = characterLattice.baseChange b_KL ((CommGroupScheme.baseChange b_K).obj B.S)
        (characterLattice.baseChange b_K B.S (simpleRestriction B P hj a)) :=
      (Descent.characterBaseChange_tower b_K b_KL b_L
        (algebraBaseMap_comp_algebraBaseMap k K L) B.S (simpleRestriction B P hj a)).symm
    _ = _ := by
      rw [baseChange_simpleRestriction B P hj, characterLattice.baseChange_precomp,
        baseChange_simpleRestriction B P_L hj, characterTowerEquiv_comp]
      let s : B.S ⟶ P.torus := Additive.ofMul (torusCentralizerFactor B.i hj)
      let s_KL := (CommGroupScheme.baseChange b_KL).map ((CommGroupScheme.baseChange b_K).map s)
      exact congrArg (s_KL ≫ ·) (extendedSimpleChar P a).symm

private theorem descendExtendedSimpleParameters [FiniteDimensional k L] [IsGalois k L]
    (c_L : (P_L).pinning.base.support → Lˣ)
    (hc_L : ∀ (σ : L ≃ₐ[k] L) (a : (P_L).pinning.base.support),
      (c_L ((P_L).action σ a) : L) = σ (c_L a : L)) :
    ∃ c : P.pinning.base.support → Kˣ,
      (∀ (σ : K ≃ₐ[k] K) (a : P.pinning.base.support),
        (c (P.action σ a) : K) = σ (c a : K)) ∧
      ∀ a : P.pinning.base.support, algebraMap K L (c a : K) = (c_L (i_L a) : L) := by
  classical
  let : FiniteDimensional K L := FiniteDimensional.right k K L
  let : IsGalois K L := IsGalois.tower_top_of_isGalois k K L
  have hdesc (a : P.pinning.base.support) :
      ∃ x : K, algebraMap K L x = (c_L (i_L a) : L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (c_L (i_L a) : L)).mpr
    intro τ
    have h := hc_L (τ.restrictScalars k) (i_L a)
    change (c_L (P.extendedAction (τ.restrictScalars k) (i_L a)) : L) =
      τ (c_L (i_L a) : L) at h
    rw [P.extendedAction_apply, GaloisPoint.restrictNormal_relativeAut, map_one,
      Equiv.Perm.one_apply] at h
    exact h.symm
  choose c hc using hdesc
  have hc₀ (a : P.pinning.base.support) : c a ≠ 0 := by
    intro h
    exact (c_L (i_L a)).ne_zero (by simpa only [h, map_zero] using (hc a).symm)
  refine ⟨fun a => Units.mk0 (c a) (hc₀ a), ?_, hc⟩
  intro σ a
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := K) (E := L) σ
  have hτσ : τ.restrictNormal K = σ := hτ
  have h := hc_L τ (i_L a)
  change (c_L (P.extendedAction τ (i_L a)) : L) = τ (c_L (i_L a) : L) at h
  rw [P.extendedAction_apply, hτσ] at h
  apply (algebraMap K L).injective
  change algebraMap K L (c (P.action σ a)) = algebraMap K L (σ (c a))
  calc
    _ = (c_L (i_L (P.action σ a)) : L) := hc _
    _ = τ (c_L (i_L a) : L) := h
    _ = τ (algebraMap K L (c a)) := congrArg τ (hc a).symm
    _ = _ := by rw [← hτσ, AlgEquiv.restrictNormal_commutes]

end SplittingTower

section Translation

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  [FiniteDimensional k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
  (P : GaloisCompatiblePinningData k K G) (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
  (hjc : IsClosedSubgroup P.inclusion)

set_option maxHeartbeats 1000000 in
/-- A translate that is a Chevalley point has equivariant adjoint-torus coordinates
over the original splitting field. -/
theorem isAdjointTorusTranslation_of_isChevalleyPoint (w : V B.S)
    (hw : B.IsChevalleyPoint hv hH ((rootAnnihilator B.i).mkQ w +ᵥ B.chevalleyPoint hv hH P hj hjc)) :
    B.IsAdjointTorusTranslation hH P hj w := by
  obtain ⟨E, _, _, _, _, Q, hjQ, hjcQ, hQ⟩ := hw
  obtain ⟨L, _, _, _, _, _, _, _, _⟩ := exists_finiteGalois_containing k K E
  let : FiniteDimensional K L := FiniteDimensional.right k K L
  let : FiniteDimensional E L := FiniteDimensional.right k E L
  let P_L := P.extendSplittingField (L := L)
  let Q_L := Q.extendSplittingField (L := L)
  have heq : B.chevalleyPoint hv hH Q_L hjQ hjcQ =
      (rootAnnihilator B.i).mkQ w +ᵥ B.chevalleyPoint hv hH P_L hj hjc := by
    calc
      _ = B.chevalleyPoint hv hH Q hjQ hjcQ :=
        (B.chevalleyPoint_extendSplittingField (L := L) hv hH Q hjQ hjcQ).symm
      _ = (rootAnnihilator B.i).mkQ w +ᵥ B.chevalleyPoint hv hH P hj hjc := hQ
      _ = _ := congrArg ((rootAnnihilator B.i).mkQ w +ᵥ ·)
        (B.chevalleyPoint_extendSplittingField (L := L) hv hH P hj hjc)
  obtain ⟨c_L, hc_L, hval_L⟩ :=
    exists_equivariantParameters_of_chevalleyPoint_eq_vadd P_L Q_L hv hH B hj hjQ hjc hjcQ w heq
  obtain ⟨c, hc, hmap⟩ := descendExtendedSimpleParameters P c_L hc_L
  refine ⟨c, hc, ?_⟩
  intro a χ hχ
  rw [eq_simpleRestriction_of_baseChange B P hj hχ]
  let a_L := P.extendedSimpleEquiv (L := L) a
  calc
    _ = (eval B.S (simpleRestriction B P_L hj a_L) w : WithTop ℝ) :=
      congrArg (fun α => (eval B.S α w : WithTop ℝ))
        (simpleRestriction_extendSplittingField (L := L) P B hj a)
    _ = henselianSeparableAddValuation v hH L (c_L a_L : L) := hval_L a_L
    _ = _ := by
      have h := hmap a
      change (IsScalarTower.toAlgHom k K L) (c a : K) = (c_L a_L : L) at h
      rw [← h, henselianSeparableAddValuation_algHom]

end Translation

/-- KP Proposition 6.1.22 for the unadjusted Chevalley point of a Galois-compatible pinning. -/
theorem quasiSplitChevalleyTranslation : QuasiSplitChevalleyTranslationStatement := by
  intro k K _ _ _ _ _ G _ v hv hH B P hj hjc w
  exact ⟨isAdjointTorusTranslation_of_isChevalleyPoint hv hH B P hj hjc w,
    isChevalleyPoint_of_isAdjointTorusTranslation hv hH B P hj hjc w⟩

end Langlands.Geometry.Building
