import Langlands.Covering.CentralCoverFixedProfileConstantTerm

/-! Linear combinations and left translates of covering automorphic functions. -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

universe u v

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (Γ : Subgroup E) (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))

local notation "Z" => AdelicEnvelopingCenter F G hsmooth
local notation "op" => plotSmoothCenterAction F G hsmooth hcalc
local notation "Auto" => IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ Kinf rho

private theorem finite_centerQuotient_inf (I J : Ideal Z)
    [Module.Finite ℂ (Z ⧸ I.restrictScalars ℂ)] [Module.Finite ℂ (Z ⧸ J.restrictScalars ℂ)] :
    Module.Finite ℂ (Z ⧸ (I ⊓ J).restrictScalars ℂ) := by
  let P := I.restrictScalars ℂ
  let Q := J.restrictScalars ℂ
  change Module.Finite ℂ (Z ⧸ (P ⊓ Q))
  have hker : (P.mkQ.prod Q.mkQ).ker = P ⊓ Q := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  let e := (P ⊓ Q).liftQ (P.mkQ.prod Q.mkQ) hker.ge
  exact Module.Finite.of_injective e (LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot _ _ _ hker.le))

omit [IsTopologicalGroup E] in
private theorem finiteLevel_inf {L M : Subgroup E} (hL : IsFiniteLevelSubgroup π L)
    (hM : IsFiniteLevelSubgroup π M) : IsFiniteLevelSubgroup π (L ⊓ M) := by
  obtain ⟨U, hU, hU₀⟩ := hL.2
  obtain ⟨V, hV, hV₀⟩ := hM.2
  exact ⟨fun y hy => hL.1 y hy.1, U ∩ V, Filter.inter_mem hU hV,
    fun y hy h => ⟨hU₀ y hy.1 h, hV₀ y hy.2 h⟩⟩

/-- The automorphic functions for a fixed left subgroup and archimedean compact
form a complex submodule. -/
def coverAutomorphicFunctionsOn : Submodule ℂ (E → ℂ) where
  carrier := {f | Auto f}
  zero_mem' := by
    let L := (infinite F G).toMonoidHom.comp π |>.ker
    have hL : IsFiniteLevelSubgroup π L :=
      ⟨fun _ h => h, Set.univ, Filter.univ_mem, fun _ _ h => h⟩
    refine ⟨fun _ _ _ => rfl, isSmoothFunction_of_coverSmoothLevel hL 0, ?_, ?_,
      (coverModerateGrowthSubmodule (π := π) rho hN).zero_mem⟩
    · apply HasCoverCompactProfiles.isInfiniteSubgroupFinite (V := ⊥) Kinf
      exact fun _ => Submodule.zero_mem _
    · refine ⟨⊤, ?_, fun z _ x t ht => ?_⟩
      · change Module.Finite ℂ (Z ⧸ (⊤ : Submodule ℂ Z))
        infer_instance
      · have hz : IsArchimedeanSlice π (0 : E → ℂ) x (0 : InfinitePlotSmoothFunctions F G).val :=
          Filter.Eventually.of_forall fun _ _ _ => rfl
        change (plotSmoothEnvelopingAction F G hsmooth hcalc z.val t).val 1 = 0
        rw [plotSmoothEnvelopingAction_slice_eq hcalc hπ.isCoveringMap ht hz z.val, map_zero]
        rfl
  add_mem' {f g} hf hg := by
    obtain ⟨hLf, hSf, hKf, hZf, hGf⟩ := hf
    obtain ⟨hLg, hSg, hKg, hZg, hGg⟩ := hg
    obtain ⟨L, hL, hRf⟩ := hSf.2.2
    obtain ⟨M, hM, hRg⟩ := hSg.2.2
    let u : coverSmoothLevel π (L ⊓ M) := ⟨f, hSf.1, hSf.2.1, fun l hl => hRf l hl.1⟩
    let v : coverSmoothLevel π (L ⊓ M) := ⟨g, hSg.1, hSg.2.1, fun l hl => hRg l hl.2⟩
    obtain ⟨Pf, hPf, _, _, hcf⟩ := exists_finite_coverCompactProfiles Kinf ⟨f, hSf.1⟩ hKf
    obtain ⟨Pg, hPg, _, _, hcg⟩ := exists_finite_coverCompactProfiles Kinf ⟨g, hSg.1⟩ hKg
    let : FiniteDimensional ℂ Pf := hPf
    let : FiniteDimensional ℂ Pg := hPg
    refine ⟨fun x hx y => congrArg₂ (· + ·) (hLf x hx y) (hLg x hx y),
      isSmoothFunction_of_coverSmoothLevel (finiteLevel_inf hL hM) (u + v), ?_, ?_,
      (coverModerateGrowthSubmodule (π := π) rho hN).add_mem hGf hGg⟩
    · apply HasCoverCompactProfiles.isInfiniteSubgroupFinite (V := Pf ⊔ Pg) Kinf
      exact fun x => (Pf ⊔ Pg).add_mem ((show Pf ≤ Pf ⊔ Pg from le_sup_left) (hcf x))
        ((show Pg ≤ Pf ⊔ Pg from le_sup_right) (hcg x))
    · obtain ⟨I, hI, kf⟩ := hZf
      obtain ⟨J, hJ, kg⟩ := hZg
      refine ⟨I ⊓ J, finite_centerQuotient_inf hsmooth I J, fun z hz x t ht => ?_⟩
      obtain ⟨a, ha⟩ := hSf.2.1 x
      obtain ⟨b, hb⟩ := hSg.2.1 x
      change (plotSmoothEnvelopingAction F G hsmooth hcalc z.val t).val 1 = 0
      rw [plotSmoothEnvelopingAction_slice_eq hcalc hπ.isCoveringMap (h' := a + b) ht (ha.add hb) z.val,
        map_add]
      change (op z a).val 1 + (op z b).val 1 = 0
      rw [kf z hz.1 x a ha, kg z hz.2 x b hb, add_zero]
  smul_mem' c f hf := by
    obtain ⟨hInv, hSm, hK, hZ, hG⟩ := hf
    obtain ⟨L, hL, hR⟩ := hSm.2.2
    let u : coverSmoothLevel π L := ⟨f, hSm.1, hSm.2.1, hR⟩
    obtain ⟨P, hP, _, _, hProf⟩ := exists_finite_coverCompactProfiles Kinf ⟨f, hSm.1⟩ hK
    let : FiniteDimensional ℂ P := hP
    refine ⟨fun x hx y => congrArg (c * ·) (hInv x hx y), isSmoothFunction_of_coverSmoothLevel hL (c • u),
      HasCoverCompactProfiles.isInfiniteSubgroupFinite Kinf (V := P) (fun x => P.smul_mem c (hProf x)), ?_,
      (coverModerateGrowthSubmodule (π := π) rho hN).smul_mem c hG⟩
    obtain ⟨I, hI, hkill⟩ := hZ
    refine ⟨I, hI, fun z hz x t ht => ?_⟩
    obtain ⟨a, ha⟩ := hSm.2.1 x
    change (plotSmoothEnvelopingAction F G hsmooth hcalc z.val t).val 1 = 0
    rw [plotSmoothEnvelopingAction_slice_eq hcalc hπ.isCoveringMap (h' := c • a) ht (ha.smul c) z.val,
      map_smul]
    change c * (op z a).val 1 = 0
    rw [hkill z hz x a ha, mul_zero]

include hN in
/-- Left translation by a point carrying the left invariance subgroup into
itself preserves covering automorphy. -/
theorem coverAutomorphic_leftTranslate {f : E → ℂ} (hf : Auto f) {b : E}
    (hb : ∀ x ∈ Γ, b * x * b⁻¹ ∈ Γ) : Auto (fun e => f (b * e)) := by
  obtain ⟨hInv, hSm, hK, hZ, hGrowth⟩ := hf
  obtain ⟨L, hL, hR⟩ := hSm.2.2
  let u : coverSmoothLevel π L := ⟨f, hSm.1, hSm.2.1, hR⟩
  obtain ⟨P, hP, _, _, hProf⟩ := exists_finite_coverCompactProfiles Kinf ⟨f, hSm.1⟩ hK
  let : FiniteDimensional ℂ P := hP
  refine ⟨fun x hx e => ?_, isSmoothFunction_of_coverSmoothLevel hL (coverSmoothLevelLeftTranslation b u),
    HasCoverCompactProfiles.isInfiniteSubgroupFinite Kinf (V := P) (fun x => ?_), ?_, ?_⟩
  · change f (b * (x * e)) = f (b * e)
    rw [show b * (x * e) = (b * x * b⁻¹) * (b * e) by group, hInv _ (hb x hx)]
  · have h := hProf (b * x)
    change (fun k : infiniteSubgroupPreimage π Kinf => f ((b * x) * k)) ∈ P at h
    simpa only [mul_assoc] using h
  · obtain ⟨I, hI, hkill⟩ := hZ
    refine ⟨I, hI, fun z hz x t ht => hkill z hz (b * x) t ?_⟩
    filter_upwards [ht] with y hy
    simpa only [mul_assoc] using hy
  · obtain ⟨C, r, hC, hr, hBd⟩ := (coverModerateGrowth_iff_heightBound rho hN f).mp hGrowth
    let H := adelicHeight F G rho
    have h₀ (x : AdelicGroupPoints F G) : 0 < H x := zero_lt_one.trans_le (one_le_adelicHeight F G rho hN x)
    refine (coverModerateGrowth_iff_heightBound rho hN _).mpr
      ⟨C * H (π b) ^ r, r, mul_pos hC (Real.rpow_pos_of_pos (h₀ _) _), hr, fun e => ?_⟩
    calc
      ‖f (b * e)‖ ≤ C * H (π (b * e)) ^ r := hBd _
      _ ≤ C * (H (π b) * H (π e)) ^ r := by
        rw [map_mul]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h₀ _).le (adelicHeight_mul_le F G rho hN _ _) hr) hC.le
      _ = C * H (π b) ^ r * H (π e) ^ r := by rw [Real.mul_rpow (h₀ _).le (h₀ _).le, mul_assoc]

/-- A span of left translates by points normalizing the left invariance subgroup consists
of automorphic functions. -/
def CoverAutomorphicTranslateSpanStatement (B : Set E) (f : E → ℂ) : Prop :=
  have := hπ
  have := hN
  Auto f → (∀ b ∈ B, ∀ x ∈ Γ, b * x * b⁻¹ ∈ Γ) →
  Submodule.span ℂ ((fun b e => f (b * e)) '' B) ≤ coverAutomorphicFunctionsOn hπ rho hN hsmooth hcalc Γ Kinf

theorem coverAutomorphicTranslateSpan (B : Set E) (f : E → ℂ) :
    CoverAutomorphicTranslateSpanStatement hπ rho hN hsmooth hcalc Γ Kinf B f := by
  intro hf hb
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hbB, rfl⟩
  exact coverAutomorphic_leftTranslate rho hN hsmooth hcalc Γ Kinf hf (hb b hbB)

end Langlands.Covering.CentralCover
