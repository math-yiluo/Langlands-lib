import Langlands.Representation.RealReductive.CompactCartanProjectedHeight
import Langlands.Representation.RealReductive.CompactCartanForcedBottomWeight
import Langlands.Representation.RealReductive.HarishChandraTranslationExactness
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthReductionProof

/-! # Intersection of nonzero submodules via translation -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w z r

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {X₀ : 𝔱}
  {ht : R.IsCompactCartan 𝔱} {hd : R.IsPositiveSystem 𝔱 Δ} {H : ℝ}
  {X : GKModule.{u,v,w} R} {F : GKModule.{u,v,z} R} {Y : GKModule.{u,v,r} R}

local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "P" => R.compactPositiveRoots Δ
local notation "b" => R.compactCartanLowestKTypeWeight Δ

/-- A stable subspace meeting the height bound contains the bottom line. -/
theorem bottomWeight_le_stable_of_forced {lam ν : W}
    (h : ForcesBottomWeight.{u,v,r} R ht hd lam X₀ H) (hadm : Y.IsAdmissible)
    (hχ : HasSpecifiedInfinitesimalCharacter R Y.lieAction (R.compactCartanCentralCharacter ht hd lam))
    (hs : R.HasLowestCompactCartanHighestWeight P Δ (b lam) Y.lieAction)
    {T : Submodule ℂ Y.Space} (hT : IsGKSubmodule Y.compactAction Y.lieAction T)
    {y : Y.Space} (hy : y ∈ T) (hy0 : y ≠ 0)
    (hyw : y ∈ R.compactCartanHighestWeightSpace P Y.lieAction ν)
    (hle : (ν X₀).im ≤ (b lam X₀).im + H) :
    R.compactCartanHighestWeightSpace P Y.lieAction (b lam) ≤ T := by
  let V := Y.ofStable ⟨T, hT⟩
  let j := T.subtype.intertwiningMap_of_isIntertwiningMap V.compactAction Y.compactAction
    fun _ _ => rfl
  have hw : R.compactCartanHighestWeightSpace P V.lieAction ν ≠ ⊥ := by
    obtain ⟨hw, hk⟩ := R.mem_compactCartanHighestWeightSpace.mp hyw
    refine (Submodule.ne_bot_iff _).mpr ⟨(⟨y, hy⟩ : T), R.mem_compactCartanHighestWeightSpace.mpr
      ⟨R.mem_compactCartanWeightSpace.mpr ?_, ?_⟩, fun he => hy0 (congrArg Subtype.val he)⟩
    · exact fun Z => Subtype.ext (R.mem_compactCartanWeightSpace.mp hw Z)
    · exact fun a ha Z hZ => Subtype.ext (hk a ha Z hZ)
  have hb := R.bottomWeight_le_range_of_forced (V := V) (X := Y) h hadm hχ hs j
    Subtype.val_injective (fun _ _ => rfl) ⟨ν, hw, hle⟩
  intro x hx
  obtain ⟨z, rfl⟩ := hb hx
  exact z.property

private theorem coordinate_mem_of_quotient_zero {ι : Type*} [DecidableEq ι]
    (B : Module.Basis ι ℂ F.Space) (i : ι) (S : Submodule ℂ X.Space)
    {t : X.Space ⊗[ℂ] F.Space} (ht : S.mkQ.rTensor F.Space t = 0) :
    tensorWeightCoordinate B i t ∈ S := by
  have he (v : X.Space ⊗[ℂ] F.Space) : S.mkQ (tensorWeightCoordinate B i v) =
      tensorWeightCoordinate B i (S.mkQ.rTensor F.Space v) := by
    induction v using TensorProduct.inductionOn with
    | add a c ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
    | tmul x y => rw [LinearMap.rTensor_tmul, tensorWeightCoordinate_tmul,
        tensorWeightCoordinate_tmul, map_smul]
  rw [← Submodule.Quotient.mk_eq_zero]
  exact (he t).trans (by rw [ht, map_zero])

set_option maxHeartbeats 600000 in
/-- Every coefficient of the section of a bottom vector lies in the original
submodule if it contains a compact highest vector meeting the height bound. -/
theorem bottomSection_mem_of_detected [ConnectedSpace G] [FiniteDimensional ℂ F.Space]
    {lam μ ν : W} (hp : ∀ a ∈ Δ, 0 < (a X₀).im)
    (h : ForcesBottomWeight.{u,v,r} R ht hd (lam + μ) X₀ H) (hadm : Y.IsAdmissible)
    (hχ : HasSpecifiedInfinitesimalCharacter R Y.lieAction
      (R.compactCartanCentralCharacter ht hd (lam + μ)))
    (hs : R.HasLowestCompactCartanHighestWeight P Δ (b (lam + μ)) Y.lieAction)
    {f₀ : F.Space} (hf : R.IsCyclicFullHighestWeightVector Δ F.lieAction μ f₀)
    {p : X.Space ⊗[ℂ] F.Space →ₗ[ℂ] Y.Space} {s : Y.Space →ₗ[ℂ] X.Space ⊗[ℂ] F.Space}
    {e : R.envelopingCenter} (hi : (X.tensor F).IsIntertwiner Y p)
    (hj : Y.IsIntertwiner (X.tensor F) s)
    (he : ∀ t, s (p t) = lift ℂ (X.tensor F).lieAction e.val t)
    {S : Submodule ℂ X.Space} (hS : IsGKSubmodule X.compactAction X.lieAction S)
    {x : X.Space} (hx : x ∈ S) (hxw : x ∈ R.compactCartanHighestWeightSpace P X.lieAction ν)
    (hn : ∃ f, p (x ⊗ₜ[ℂ] f) ≠ 0) (hle : (ν X₀).im ≤ (b lam X₀).im + H)
    {y : Y.Space} (hy : y ∈ R.compactCartanHighestWeightSpace P Y.lieAction (b (lam + μ)))
    {ι : Type*} [DecidableEq ι] (B : Module.Basis ι ℂ F.Space) (i : ι) :
    tensorWeightCoordinate B i (s y) ∈ S := by
  let Q := X.quotientOf S hS
  have hq : X.IsIntertwiner Q S.mkQ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  let q := S.mkQ.rTensor F.Space
  have hqt : (X.tensor F).IsIntertwiner (Q.tensor F) q := hq.rTensor F
  let T := LinearMap.ker (q.comp s)
  have hT : IsGKSubmodule Y.compactAction Y.lieAction T := by
    constructor
    · intro k z hz
      change q (s z) = 0 at hz
      change q (s (Y.compactAction k z)) = 0
      rw [hj.1]
      exact (hqt.1 k (s z)).trans ((congrArg ((Q.tensor F).compactAction k) hz).trans (map_zero _))
    · intro Z z hz
      change q (s z) = 0 at hz
      change q (s (Y.lieAction Z z)) = 0
      rw [hj.2]
      exact (hqt.2 Z (s z)).trans ((congrArg ((Q.tensor F).lieAction Z) hz).trans (map_zero _))
  obtain ⟨η, f, hz, hw, hb⟩ := R.projectedHeightBound ht hd hp hxw hf hi hn
  have hzT : p (x ⊗ₜ[ℂ] f) ∈ T := by
    change q (s (p _)) = 0
    have hq0 : q (x ⊗ₜ[ℂ] f) = 0 := by
      change S.mkQ.rTensor F.Space _ = 0
      rw [LinearMap.rTensor_tmul, show S.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hx,
        TensorProduct.zero_tmul]
    rw [he, lift_apply_map_of_intertwines _ _ q hqt.2, hq0, map_zero]
  have hη : (η X₀).im ≤ (b (lam + μ) X₀).im + H := by
    rw [show b (lam + μ) = b lam + μ by unfold compactCartanLowestKTypeWeight; abel,
      LinearMap.add_apply, Complex.add_im]
    linarith
  exact coordinate_mem_of_quotient_zero R (X := X) (F := F) B i S
    (R.bottomWeight_le_stable_of_forced (Y := Y) h hadm hχ hs hT hzT hz hw hη hy)

/-- The nonzero jointly stable subspaces have pairwise nonzero intersection. -/
def HasIntersectingSubmodules (X : GKModule.{u,v,w} R) : Prop :=
  ∀ S T : Submodule ℂ X.Space, IsGKSubmodule X.compactAction X.lieAction S →
    IsGKSubmodule X.compactAction X.lieAction T → S ≠ ⊥ → T ≠ ⊥ → S ⊓ T ≠ ⊥

set_option maxHeartbeats 800000 in
/-- A detecting shift with forced bottom for each height bound rules out disjoint
nonzero submodules. Only the two chosen compact highest vectors determine the bound. -/
theorem intersectingSubmodules_of_shifts [ConnectedSpace G] (ht : R.IsCompactCartan 𝔱)
    (hd : R.IsPositiveSystem 𝔱 Δ) (hp : ∀ a ∈ Δ, 0 < (a X₀).im) (lam : W)
    (hshift : ∀ H : ℝ, ∃ (μ : W) (F : GKModule.{u,v,z} R) (Y : GKModule.{u,v,r} R),
      FiniteDimensional ℂ F.Space ∧ (∃ f, R.IsCyclicFullHighestWeightVector Δ F.lieAction μ f) ∧
      X.HasDetectingTensorProjection F Y ∧ ForcesBottomWeight.{u,v,r} R ht hd (lam + μ) X₀ H ∧
      Y.IsAdmissible ∧ HasSpecifiedInfinitesimalCharacter R Y.lieAction
        (R.compactCartanCentralCharacter ht hd (lam + μ)) ∧
      R.HasLowestCompactCartanHighestWeight P Δ (b (lam + μ)) Y.lieAction) :
    R.HasIntersectingSubmodules X := by
  classical
  intro S T hS hT hSn hTn
  obtain ⟨ν, x, hx, hx0, hxw⟩ := R.exists_compactHighest_in_subspace (X := X) ht hp S hS.1 hSn
  obtain ⟨τ, z, hz, hz0, hzw⟩ := R.exists_compactHighest_in_subspace (X := X) ht hp T hT.1 hTn
  let H := max (ν X₀).im (τ X₀).im - (b lam X₀).im
  obtain ⟨μ, F, Y, hF, ⟨f, hf⟩, ⟨p, s, e, hi, hj, hps, he, hn⟩, h, ha, hc, hs⟩ := hshift H
  have hbot : R.compactCartanHighestWeightSpace P Y.lieAction (b (lam + μ)) ≠ ⊥ := by
    intro h0
    have h1 := hs.1
    rw [h0, finrank_bot] at h1
    exact zero_ne_one h1
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hbot
  have hsy : s y ≠ 0 := fun h0 => hy0 ((hps y).symm.trans (by rw [h0, map_zero]))
  let B := Module.finBasis ℂ F.Space
  let c := TensorProduct.equivFinsuppOfBasisRight B (s y)
  obtain ⟨i, hi0⟩ := Finsupp.support_nonempty_iff.mpr (show c ≠ 0 from
    fun h0 => hsy ((TensorProduct.equivFinsuppOfBasisRight B).map_eq_zero_iff.mp h0))
  have heq : (b lam X₀).im + H = max (ν X₀).im (τ X₀).im := by unfold H; ring
  refine (Submodule.ne_bot_iff _).mpr ⟨tensorWeightCoordinate B i (s y), ⟨?_, ?_⟩,
    Finsupp.mem_support_iff.mp hi0⟩
  · exact R.bottomSection_mem_of_detected hp h ha hc hs hf hi hj he hS hx hxw (hn x hx0)
      (by rw [heq]; exact le_max_left _ _) hy B i
  · exact R.bottomSection_mem_of_detected hp h ha hc hs hf hi hj he hT hz hzw (hn z hz0)
      (by rw [heq]; exact le_max_right _ _) hy B i

end Langlands.RealReductive.RealReductiveGroup
