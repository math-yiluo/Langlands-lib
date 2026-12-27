import Langlands.Endoscopy.Rigid.Global.FundamentalSquare
import Langlands.Endoscopy.Rigid.Global.NormLocalization

/-! # Localization into the local reductive cocharacter groups -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois CocharacterData GroupScheme.AlgebraicFundamentalGroup

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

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
local notation "q" => fundamentalGroupMap F K X.G X.Gbar h.reductive h.reductive_bar X.q
local notation "ρ" => fundamentalGroupGalois F X.Gbar K h.reductive_bar

open private equiv_sub from Langlands.Endoscopy.Rigid.Global.TorusCompletion

private theorem equiv_sum {A D I : Type*} [AddCommGroup A] [AddCommGroup D]
    (u : A ≃ₗ[ℤ] D) (s : Finset I) (f : I → A) :
    u (∑ i ∈ s, f i) = ∑ i ∈ s, u (f i) := map_sum u _ _

theorem fundamentalCompletion_augmentation :
    ((C).augmentationAt ((P).dot v)).map (e).toLinearMap = augmentationImageRed hv := by
  have he := fundamentalCompletion_map ι v a.source a.target h.reductive h.reductive_bar
    X.q a.torusMap a.comm
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, y, hσ, hy, rfl⟩
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨τ, rfl⟩ := (absoluteSystem_stabilizer ι v σ).mp hσ
    apply Submodule.subset_span
    refine ⟨τ, fundamentalCompletion ι v a.source h.reductive x, ?_⟩
    change e (ρ (decomp ι v τ) (q x) - q x) = _
    rw [equiv_sub, fundamentalCompletion_action, he]
    rfl
  · apply Submodule.span_le.mpr
    rintro _ ⟨τ, y, rfl⟩
    obtain ⟨x, rfl⟩ := (fundamentalCompletion ι v a.source h.reductive).surjective y
    refine ⟨ρ (decomp ι v τ) (q x) - q x,
      Submodule.subset_span ⟨decomp ι v τ, q x, (absoluteSystem_stabilizer ι v _).mpr ⟨τ, rfl⟩,
        ⟨x, rfl⟩, rfl⟩, ?_⟩
    rw [LinearEquiv.coe_coe, equiv_sub, fundamentalCompletion_action, he]
    rfl

/-- The full local augmentation quotient in completed coordinates. -/
def completedReductivePlus :
    (C).LocalPlus ((P).dot v) ≃ₗ[ℤ] YbarPlusRed hv :=
  Submodule.Quotient.equiv _ _ e (fundamentalCompletion_augmentation ι h a v)

theorem completedReductivePlus_mk (y : fundamentalGroup F X.Gbar K h.reductive_bar) :
    completedReductivePlus ι h a v (((C).augmentationAt ((P).dot v)).mkQ y) =
      Submodule.Quotient.mk (e y) := rfl

theorem fundamentalCompletion_normZero {i : Index F} (hi : i.Splits C)
    (y : fundamentalGroup F X.Gbar K h.reductive_bar) (hy : Index.placeNorm ι i C v y = 0) :
    Rigid.IsNormZero hv (e y) := by
  refine ⟨i.atPlace ι v, ?_, ?_⟩
  · intro σ hσ z
    obtain ⟨x, rfl⟩ := (e).surjective z
    have hq : i.quotient (decomp ι v σ) = i.quotient 1 := by
      rw [map_one]
      exact (QuotientGroup.eq_one_iff (decomp ι v σ)).mpr hσ
    have hρ : ρ (decomp ι v σ) = ρ 1 := hi _ _ hq
    exact (fundamentalCompletion_action ι v a.target h.reductive_bar σ x).symm.trans
      (by rw [hρ, map_one]; rfl)
  · have hm := congrArg e hy
    rw [Index.placeNorm_apply, equiv_sum, LinearEquiv.map_zero] at hm
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) hm
    exact (fundamentalCompletion_action ι v a.target h.reductive_bar (Quotient.out t) y).symm

/-- Every transported localization belongs to the local norm kernel
used in rigid reductive duality. -/
theorem completedReductivePlus_mem (x : ReductivePlusTor ι h) :
    completedReductivePlus ι h a v ((cocharacterLocalization ι C v
      (reductiveToTor ι h x)).val) ∈ YbarPlusTorRed hv := by
  obtain ⟨i, hi, hy⟩ := globalNorm_local_representatives ι x
  obtain ⟨y, hn, he⟩ := hy v
  change completedReductivePlus ι h a v
    ((C).localize (P).chosen (Transporters.choose _ ((P).dot v)) x.val) ∈ _
  rw [← he, completedReductivePlus_mk]
  exact Submodule.subset_span ⟨_, fundamentalCompletion_normZero ι h a v hi y hn, rfl⟩

/-- The cocharacter localization of a global reductive pair, including
the norm condition in the target at archimedean places. -/
def reductiveLatticeLocalization :
    ReductivePlusTor ι h →ₗ[ℤ] YbarPlusTorRed hv :=
  ((completedReductivePlus ι h a v).toLinearMap.comp
    ((Submodule.torsion ℤ ((C).LocalPlus ((P).dot v))).subtype.comp
      ((cocharacterLocalization ι C v).comp (reductiveToTor ι h)))).codRestrict _
        (completedReductivePlus_mem ι h a v)

theorem reductiveLatticeLocalization_val (x : ReductivePlusTor ι h) :
    (reductiveLatticeLocalization ι h a v x).val =
      completedReductivePlus ι h a v ((cocharacterLocalization ι C v (reductiveToTor ι h x)).val) :=
  rfl

theorem reductiveLatticeLocalization_support (x : ReductivePlusTor ι h) :
    {w | reductiveLatticeLocalization ι h a w x ≠ 0}.Finite := by
  obtain ⟨s, hs⟩ := (P).localizeTor_support C (reductiveToTor ι h x)
  refine s.finite_toSet.subset fun w hw => (hs w).resolve_right fun he => hw ?_
  apply Subtype.ext
  change cocharacterLocalization ι C w (reductiveToTor ι h x) = 0 at he
  rw [reductiveLatticeLocalization_val, he, Submodule.coe_zero, LinearEquiv.map_zero]
  rfl

end Langlands.Endoscopy.Rigid.Global
