import Langlands.Endoscopy.Rigid.Global.ReductiveLocalization
import Langlands.Endoscopy.Rigid.Global.NormDetection
import Langlands.Endoscopy.Rigid.Reductive.NormLattice
import Langlands.Endoscopy.Rigid.YbarTorsionProof

/-! # The sum obstruction for reductive cocharacters -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois CocharacterData GroupScheme.AlgebraicFundamentalGroup

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
  {X : ReductiveObject F} (h : X.IsValid (AlgebraicClosure F)) (a : CompatibleChoices X.q)
  (v : Place F)

local notation "K" => AlgebraicClosure F
local notation "L" => Completion v
local notation "M" => AlgebraicClosure (Completion v)
local notation "C" => reductiveCoefficients h
local notation "P" => absoluteSystem ι
local notation "hv" => completedReductivePair_valid X v h
local notation "e" => fundamentalCompletion ι v a.target h.reductive_bar

open private equiv_sum from Langlands.Endoscopy.Rigid.Global.ReductiveLocalization

theorem eventuallyLocalNormZero_of_completed (x : (C).LocalPlus ((P).dot v))
    (hx : completedReductivePlus ι h a v x ∈ YbarPlusTorRed hv) :
    EventuallyLocalNormZero ι C v x := by
  obtain ⟨y, rfl⟩ := ((C).augmentationAt ((P).dot v)).mkQ_surjective x
  rw [completedReductivePlus_mk] at hx
  obtain ⟨J, hs, hz⟩ := (ReductiveLattice.isNormZero_iff hv).mpr hx
  apply eventuallyLocalNormZero_of_level ι v y J
  · intro σ hσ z
    apply (e).injective
    exact (fundamentalCompletion_action ι v a.target h.reductive_bar σ z).trans (hs σ hσ _)
  · apply (e).injective
    rw [PairingKernel.levelNorm_apply, equiv_sum, LinearEquiv.map_zero]
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) hz
    exact fundamentalCompletion_action ι v a.target h.reductive_bar (Quotient.out t) y

/-- The local reductive norm group at a completion. -/
abbrev LocalReductiveLattice := ↥(YbarPlusTorRed hv)

/-- View the local norm group in the ambient stabilizer torsion quotient. -/
def toStabilizerTor : LocalReductiveLattice h v →ₗ[ℤ] (C).LocalTor ((P).dot v) :=
  (onTorsion (completedReductivePlus ι h a v).symm.toLinearMap).comp
    (Submodule.inclusion (YbarTorsion.le_torsion hv))

theorem toStabilizerTor_apply (x : LocalReductiveLattice h v) :
    completedReductivePlus ι h a v (toStabilizerTor ι h a v x).val = x.val :=
  (completedReductivePlus ι h a v).apply_symm_apply x.val

theorem toStabilizerTor_localization (x : ReductivePlusTor ι h) :
    toStabilizerTor ι h a v (reductiveLatticeLocalization ι h a v x) =
      cocharacterLocalization ι C v (reductiveToTor ι h x) :=
  Subtype.ext ((completedReductivePlus ι h a v).symm_apply_apply _)

/-- The localization map to the direct sum of the actual local norm groups. -/
def reductiveLocalizations :
    ReductivePlusTor ι h →ₗ[ℤ] DirectSum (Place F) (LocalReductiveLattice h) where
  toFun x := DFinsupp.mk' (fun w => reductiveLatticeLocalization ι h a w x)
    (Trunc.mk ⟨(reductiveLatticeLocalization_support ι h a x).toFinset.val, fun w => by
      classical
      by_cases hw : reductiveLatticeLocalization ι h a w x = 0
      · exact .inr hw
      · exact .inl (Finset.mem_val.mpr
          (((reductiveLatticeLocalization_support ι h a x).mem_toFinset).mpr hw))⟩)
  map_add' x y := DirectSum.ext fun w => map_add (reductiveLatticeLocalization ι h a w) x y
  map_smul' n x := DirectSum.ext fun w => map_smul (reductiveLatticeLocalization ι h a w) n x

theorem reductiveLocalizations_apply (x : ReductivePlusTor ι h) :
    reductiveLocalizations ι h a x v = reductiveLatticeLocalization ι h a v x := rfl

/-- Reverse the comparison with the completed presentations at every place. -/
def reductiveToFamily :
    DirectSum (Place F) (LocalReductiveLattice h) →ₗ[ℤ] (P).LocalFamily C :=
  DirectSum.lmap (toStabilizerTor ι h a)

theorem reductiveToFamily_localizations (x : ReductivePlusTor ι h) :
    reductiveToFamily ι h a (reductiveLocalizations ι h a x) =
      (P).localizations C (reductiveToTor ι h x) :=
  DirectSum.ext fun w => toStabilizerTor_localization ι h a w x

/-- Sum in the torsion of `π₁(G/Z) / I π₁(G)`. -/
def reductiveSum : DirectSum (Place F) (LocalReductiveLattice h) →ₗ[ℤ]
    ↥(Submodule.torsion ℤ (YbarPlusRed h)) :=
  (reductiveObstructionEquiv h).toLinearMap.comp
    (((P).sumMap C).comp (reductiveToFamily ι h a))

theorem reductiveSum_localizations (x : ReductivePlusTor ι h) :
    reductiveSum ι h a (reductiveLocalizations ι h a x) = 0 := by
  change reductiveObstructionEquiv h
    ((P).sumMap C (reductiveToFamily ι h a (reductiveLocalizations ι h a x))) = _
  rw [reductiveToFamily_localizations, PlaceSystem.sumMap_localizations, LinearEquiv.map_zero]

/-- Exactness of the ambient cocharacter sequence implies the norm-kernel
version in the reductive diagram. -/
theorem reductiveSum_eq_zero_iff (hex : CocharacterExactStatement.{u,u})
    {B : Tower F} (hB : B.Admissible ι) (x : DirectSum (Place F) (LocalReductiveLattice h)) :
    reductiveSum ι h a x = 0 ↔ ∃ y : ReductivePlusTor ι h, reductiveLocalizations ι h a y = x := by
  refine ⟨fun hx => ?_, ?_⟩
  · have hs : (P).sumMap C (reductiveToFamily ι h a x) = 0 :=
      (reductiveObstructionEquiv h).injective (hx.trans (LinearEquiv.map_zero _).symm)
    obtain ⟨i, hi⟩ := exists_reductive_splitting_index h
    obtain ⟨y, hy⟩ := (hex F ι _ C i hi _).mp hs
    have he (w : Place F) :
        completedReductivePlus ι h a w (cocharacterLocalization ι C w y).val = (x w).val := by
      have hw : cocharacterLocalization ι C w y = toStabilizerTor ι h a w (x w) :=
        DFunLike.congr_fun hy w
      rw [hw, toStabilizerTor_apply]
    have hm : y.val ∈ globalNorm ι (exists_reductive_splitting_index h) := by
      apply mem_globalNorm_of_local ι hB
      intro w
      apply eventuallyLocalNormZero_of_completed ι h a w
      change completedReductivePlus ι h a w (cocharacterLocalization ι C w y).val ∈ _
      rw [he]
      exact (x w).property
    exact ⟨⟨y.val, hm⟩, DirectSum.ext fun w => Subtype.ext (he w)⟩
  · rintro ⟨y, rfl⟩
    exact reductiveSum_localizations ι h a y

end Langlands.Endoscopy.Rigid.Global
