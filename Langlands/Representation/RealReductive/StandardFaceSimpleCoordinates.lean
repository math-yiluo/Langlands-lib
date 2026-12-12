import Langlands.Representation.RealReductive.ChamberPointRootKernel
import Langlands.Representation.RealReductive.MinimalParabolicSimpleCoordinates
import Langlands.Representation.RealReductive.StandardFaceRestrictedRoots
import Langlands.Representation.RealReductive.ZeroLeviMinimalPair

/-! # Simple-root coordinates along a standard face and its complement -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair.StandardFace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R} (h : P₀.StandardFace P)

/-- The simple roots of the minimal pair which vanish at the face's regular element. -/
def vanishingSimpleRoots : Set P₀.simpleRestrictedRoots :=
  {i | (i : Module.Dual ℝ P₀.splitPart) (h.inclusion P.regularElement) = 0}

/-- The simple roots of the minimal pair which are positive at the face's regular element. -/
def activeSimpleRoots : Set P₀.simpleRestrictedRoots :=
  {i | 0 < (i : Module.Dual ℝ P₀.splitPart) (h.inclusion P.regularElement)}

instance : Fintype h.vanishingSimpleRoots := Fintype.ofFinite _

instance : Fintype h.activeSimpleRoots := Fintype.ofFinite _

theorem mem_vanishingSimpleRoots_iff {i : P₀.simpleRestrictedRoots} :
    i ∈ h.vanishingSimpleRoots ↔ i ∉ h.activeSimpleRoots :=
  ⟨fun hz hp => hp.ne' hz, fun hp => le_antisymm (le_of_not_gt hp)
    (h.regular_mem i i.property.1)⟩

theorem vanishingSimpleRoot_apply_inclusion (i : h.vanishingSimpleRoots) (H : P.splitPart) :
    (i.1 : Module.Dual ℝ P₀.splitPart) (h.inclusion H) = 0 :=
  DFunLike.congr_fun
    (h.restrictRoot_eq_zero_of_apply_regularElement_eq_zero i.1.property.1.1 i.property) H

theorem restrictRoot_activeSimpleRoot_mem_positiveRoots (i : h.activeSimpleRoots) :
    h.restrictRoot i.1 ∈ P.positiveRoots := by
  refine (h.restrictRoot_eq_zero_or_mem_positiveRoots i.1.property.1).resolve_left ?_
  intro hz
  exact i.property.ne' (DFunLike.congr_fun hz P.regularElement)

/-- The parabolic associated with the regular point of the face has the original split part. -/
theorem splitPart_chamberPointParabolic_eq (hmin : P₀.IsMinimal) :
    (P₀.chamberPointParabolic hmin (h.inclusion P.regularElement)).splitPart = P.splitPart := by
  ext X
  rw [P₀.mem_chamberPointParabolic_splitPart]
  refine ⟨fun hX => P.mem_splitPart X (P₀.splitPart_le hX.1) (P₀.dagger_eq X hX.1) ?_,
    fun hX => ⟨h.splitPart_le hX, fun Y hY hc => P.regular_spec Y hY hc X hX⟩⟩
  intro Y hY hc
  exact hX.2 Y hY (hc P.regular P.regular_mem)

/-- A vector lies in the face split part precisely when the vanishing simple roots kill it. -/
theorem mem_splitPart_iff_vanishingSimpleRoots (hmin : P₀.IsMinimal) (T : P₀.splitPart) :
    (T : 𝔸) ∈ P.splitPart ↔
      ∀ i : h.vanishingSimpleRoots, (i.1 : Module.Dual ℝ P₀.splitPart) T = 0 := by
  refine ⟨fun hT i => h.vanishingSimpleRoot_apply_inclusion i ⟨T, hT⟩, fun hT => ?_⟩
  rw [← h.splitPart_chamberPointParabolic_eq hmin, chamberPointRootKernel P₀ hmin]
  intro α hα hzero
  obtain ⟨n, hn⟩ := P₀.exists_sum_simpleRestrictedRoots hα
  let S := h.inclusion P.regularElement
  have heval (X : P₀.splitPart) :
      α X = ∑ i : P₀.simpleRestrictedRoots, (n i : ℝ) * (i : Module.Dual ℝ P₀.splitPart) X := by
    rw [hn]
    simp only [LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.smul_apply, smul_eq_mul]
  have hzsum := (heval S).symm.trans hzero
  have hnonneg (i : P₀.simpleRestrictedRoots) :
      0 ≤ (n i : ℝ) * (i : Module.Dual ℝ P₀.splitPart) S :=
    mul_nonneg (Nat.cast_nonneg _) (h.regular_mem i i.property.1)
  rw [heval]
  apply Finset.sum_eq_zero
  intro i hi
  rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnonneg j).mp hzsum i hi)
    with hz | hz
  · rw [hz, zero_mul]
  · rw [hT ⟨i, hz⟩, mul_zero]

/-- Coordinates on the face split part consist of a central coordinate and values of
the active simple roots. -/
def splitSimpleRootCoordinates (hmin : P₀.IsMinimal) :
    P.splitPart ≃ₗ[ℝ] P₀.centralSplitRange × (h.activeSimpleRoots → ℝ) := by
  classical
  let c := P₀.splitSimpleRootCoordinates hmin
  let L : P.splitPart →ₗ[ℝ] P₀.centralSplitRange × (h.activeSimpleRoots → ℝ) :=
    { toFun := fun X => ((c (h.inclusion X)).1, fun i => (c (h.inclusion X)).2 i.1)
      map_add' := fun X Y => by
        simp
        rfl
      map_smul' := fun a X => by
        simp
        rfl }
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro X Y hXY
    have hcentral : (c (h.inclusion X)).1 = (c (h.inclusion Y)).1 :=
      congrArg (fun q : P₀.centralSplitRange × (h.activeSimpleRoots → ℝ) => q.1) hXY
    have hroot (i : P₀.simpleRestrictedRoots) : (c (h.inclusion X)).2 i = (c (h.inclusion Y)).2 i := by
      by_cases hi : i ∈ h.activeSimpleRoots
      · exact congrArg (fun q : P₀.centralSplitRange × (h.activeSimpleRoots → ℝ) =>
          q.2 ⟨i, hi⟩) hXY
      · have hv := h.mem_vanishingSimpleRoots_iff.mpr hi
        change (P₀.splitSimpleRootCoordinates hmin (h.inclusion X)).2 i =
          (P₀.splitSimpleRootCoordinates hmin (h.inclusion Y)).2 i
        rw [P₀.splitSimpleRootCoordinates_snd_apply, P₀.splitSimpleRootCoordinates_snd_apply,
          h.vanishingSimpleRoot_apply_inclusion ⟨i, hv⟩ X,
          h.vanishingSimpleRoot_apply_inclusion ⟨i, hv⟩ Y]
    exact Subtype.ext (congrArg (fun T : P₀.splitPart => (T : 𝔸))
      (c.injective (Prod.ext hcentral (funext hroot))))
  · rintro ⟨z, x⟩
    let a (i : P₀.simpleRestrictedRoots) : ℝ := if hi : i ∈ h.activeSimpleRoots then x ⟨i, hi⟩ else 0
    let T := c.symm (z, a)
    have hcoord : c T = (z, a) := c.apply_symm_apply _
    have hm : (T : 𝔸) ∈ P.splitPart := (h.mem_splitPart_iff_vanishingSimpleRoots hmin T).mpr (by
      intro i
      rw [← P₀.splitSimpleRootCoordinates_snd_apply hmin T]
      change (c T).2 i.1 = 0
      rw [hcoord]
      exact dite_eq_right (h.mem_vanishingSimpleRoots_iff.mp i.property))
    refine ⟨⟨T, hm⟩, Prod.ext ?_ (funext fun i => ?_)⟩
    · change (c T).1 = z
      exact congrArg Prod.fst hcoord
    · change (c T).2 i.1 = x i
      rw [hcoord]
      exact dite_eq_left i.property

theorem splitSimpleRootCoordinates_snd_apply (hmin : P₀.IsMinimal) (H : P.splitPart)
    (i : h.activeSimpleRoots) :
    (h.splitSimpleRootCoordinates hmin H).2 i = h.restrictRoot i.1 H :=
  P₀.splitSimpleRootCoordinates_snd_apply hmin (h.inclusion H) i.1

section Complement

variable (hmin : P₀.IsMinimal)

local notation "Q" => P₀.zeroLeviMinimalPair P hmin h.splitPart_le

/-- The vanishing simple-root values are coordinates on the complementary split part
in the zero Levi. -/
def complementarySimpleRootCoordinates : (Q).splitPart ≃ₗ[ℝ] (h.vanishingSimpleRoots → ℝ) := by
  classical
  let j : (Q).splitPart →ₗ[ℝ] P₀.splitPart := Submodule.inclusion inf_le_left
  let L : (Q).splitPart →ₗ[ℝ] (h.vanishingSimpleRoots → ℝ) :=
    { toFun := fun T i => (i.1 : Module.Dual ℝ P₀.splitPart) (j T)
      map_add' := fun X Y => by ext i; simp
      map_smul' := fun a X => by ext i; simp }
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero L).mpr
    intro T hT
    have hm : (T : 𝔸) ∈ P.splitPart := (h.mem_splitPart_iff_vanishingSimpleRoots hmin (j T)).mpr
      (fun i => congrFun hT i)
    exact Subtype.ext ((P.splitProj_of_mem hm).symm.trans (LinearMap.mem_ker.mp T.property.2))
  · intro x
    let a (i : P₀.simpleRestrictedRoots) : ℝ :=
      if hi : i ∈ h.vanishingSimpleRoots then x ⟨i, hi⟩ else 0
    obtain ⟨T, hT⟩ := P₀.simpleRootEvaluation_surjective hmin a
    let pr := P₀.zeroLeviSplitProjection P hmin h.splitPart_le
    let U : P.splitPart := ⟨P.splitProj T, P.splitProj_mem T⟩
    have hproj : j (pr T) + h.inclusion U = T := by
      apply Subtype.ext
      change ((T : 𝔸) - P.splitProj T) + P.splitProj T = T
      exact sub_add_cancel _ _
    refine ⟨pr T, funext fun i => ?_⟩
    change (i.1 : Module.Dual ℝ P₀.splitPart) (j (pr T)) = x i
    have heval := congrFun hT i.1
    change (i.1 : Module.Dual ℝ P₀.splitPart) T = a i.1 at heval
    rw [← hproj, map_add, h.vanishingSimpleRoot_apply_inclusion i U, add_zero] at heval
    exact heval.trans (dite_eq_left i.property)

theorem complementarySimpleRootCoordinates_apply (T : (Q).splitPart) (i : h.vanishingSimpleRoots) :
    h.complementarySimpleRootCoordinates hmin T i =
      (i.1 : Module.Dual ℝ P₀.splitPart) ⟨T, T.property.1⟩ :=
  rfl

end Complement

/-- Being far from every face wall is equivalent to being far from the active
minimal simple-root walls by the same nonnegative threshold. -/
theorem forall_posRoots_lt_iff_activeSimpleRoots {r : ℝ} (hr : 0 ≤ r) (H : P.splitPart) :
    (∀ β ∈ P.positiveRoots, r < β H) ↔
      ∀ i : h.activeSimpleRoots, r < h.restrictRoot i.1 H := by
  refine ⟨fun hb i => hb _ (h.restrictRoot_activeSimpleRoot_mem_positiveRoots i), ?_⟩
  intro ha β hβ
  obtain ⟨_, α, hα, rfl⟩ := h.mem_positiveRoots_iff_exists_restrictRoot.mp hβ
  obtain ⟨n, hn⟩ := P₀.exists_sum_simpleRestrictedRoots hα
  have heval (X : P.splitPart) :
      h.restrictRoot α X = ∑ i : P₀.simpleRestrictedRoots,
        (n i : ℝ) * (i : Module.Dual ℝ P₀.splitPart) (h.inclusion X) := by
    rw [h.restrictRoot_apply, hn]
    simp only [LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.smul_apply, smul_eq_mul]
  have hne : ∃ i : h.activeSimpleRoots, n i.1 ≠ 0 := by
    by_contra! hz
    have hzero : h.restrictRoot α P.regularElement = 0 := by
      rw [heval]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ h.activeSimpleRoots
      · rw [hz ⟨i, hi⟩, Nat.cast_zero, zero_mul]
      · rw [h.mem_vanishingSimpleRoots_iff.mpr hi, mul_zero]
    exact hβ.2.ne' hzero
  obtain ⟨i, hi⟩ := hne
  have hpos (j : h.activeSimpleRoots) : 0 ≤ (j.1 : Module.Dual ℝ P₀.splitPart) (h.inclusion H) :=
    hr.trans (ha j).le
  rw [heval]
  exact ((ha i).trans_le (le_mul_of_one_le_left (hpos i) (by exact_mod_cast Nat.pos_of_ne_zero hi))).trans_le
    (Finset.single_le_sum (f := fun j : P₀.simpleRestrictedRoots =>
      (n j : ℝ) * (j : Module.Dual ℝ P₀.splitPart) (h.inclusion H))
      (fun j _ => by
        by_cases hj : j ∈ h.activeSimpleRoots
        · exact mul_nonneg (Nat.cast_nonneg _) (hpos ⟨j, hj⟩)
        · rw [h.vanishingSimpleRoot_apply_inclusion ⟨j, h.mem_vanishingSimpleRoots_iff.mpr hj⟩ H,
            mul_zero]) (Finset.mem_univ i.1))

end Langlands.RealReductive.ParabolicPair.StandardFace
