import Langlands.Representation.RealReductive.ChamberPointParabolic
import Langlands.Representation.RealReductive.ParabolicNilradical

/-! # The common kernel of the roots of a chamber-point Levi -/

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)

theorem iSup_rootSpace_eq_lieAlgebra :
    (⨆ α : Module.Dual ℝ P₀.splitPart, P₀.rootSpace α) = R.lieAlgebra.toSubmodule := by
  let V := ⨆ α : Module.Dual ℝ P₀.splitPart, P₀.rootSpace α
  apply le_antisymm (iSup_le fun α Y hY => (P₀.mem_rootSpace.mp hY).1)
  let i := R.lieAlgebra.toSubmodule.subtype
  have hnil : P₀.nilradical ≤ V :=
    iSup₂_le fun α _ => le_iSup (fun β => P₀.rootSpace β) α
  have hpos : R.iwasawaNilpotentSpace P₀.regularLie ≤ V.comap i :=
    Submodule.map_le_iff_le_comap.mp (P₀.iwasawaNilpotentSpace_le_nilradical.trans hnil)
  have hzero : (LieAlgebra.ad ℝ R.lieAlgebra P₀.regularLie).eigenspace 0 ≤ V.comap i := by
    intro Y hY
    have h := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hY)
    change P₀.regular * (Y : 𝔸) - (Y : 𝔸) * P₀.regular = (0 : ℝ) • (Y : 𝔸) at h
    rw [zero_smul] at h
    refine le_iSup (fun α => P₀.rootSpace α) 0 (P₀.mem_rootSpace.mpr ⟨Y.property, ?_⟩)
    intro H
    have hcomm := P₀.regular_spec Y Y.property (sub_eq_zero.mp h) H H.property
    change (H : 𝔸) * (Y : 𝔸) - (Y : 𝔸) * H =
      (0 : Module.Dual ℝ P₀.splitPart) H • (Y : 𝔸)
    rw [LinearMap.zero_apply, zero_smul]
    exact sub_eq_zero.mpr hcomm
  have hdagger : V ≤ V.comap R.dagger.linear :=
    iSup_le fun α Y hY => le_iSup (fun β => P₀.rootSpace β) (-α) (P₀.dagger_mem_rootSpace hY)
  have hneg : (R.iwasawaNilpotentSpace P₀.regularLie).map R.daggerLie ≤ V.comap i := by
    rintro Y ⟨Z, hZ, rfl⟩
    exact hdagger (hpos hZ)
  have htop : (⊤ : Submodule ℝ R.lieAlgebra) ≤ V.comap i := by
    rw [← R.iwasawaNilpotentSpace_sup_zero_sup_dagger_eq_top
      (H := P₀.regularLie) (R.mem_pSpace.mpr P₀.dagger_regular)]
    exact sup_le (sup_le hpos hzero) hneg
  intro Y hY
  exact htop (show (⟨Y, hY⟩ : R.lieAlgebra) ∈ (⊤ : Submodule ℝ R.lieAlgebra) from trivial)

private theorem mem_iSup_rootSpace_vanishing {H : P₀.splitPart} {Y : 𝔸}
    (hY : Y ∈ R.lieAlgebra) (hc : Commute (H : 𝔸) Y) :
    Y ∈ ⨆ α : Module.Dual ℝ P₀.splitPart, ⨆ (_ : α H = 0), P₀.rootSpace α := by
  let A := ⨆ α : Module.Dual ℝ P₀.splitPart, ⨆ (_ : α H = 0), P₀.rootSpace α
  let B := ⨆ α : Module.Dual ℝ P₀.splitPart, ⨆ (_ : α H ≠ 0), P₀.rootSpace α
  let E := (adOp (H : 𝔸)).eigenspace
  have hroot (α : Module.Dual ℝ P₀.splitPart) : P₀.rootSpace α ≤ E (α H) := by
    intro Z hZ
    exact Module.End.mem_eigenspace_iff.mpr ((P₀.mem_rootSpace.mp hZ).2 H)
  have hA : A ≤ E 0 := iSup₂_le fun α hα => hα ▸ hroot α
  have hB : B ≤ ⨆ r : ℝ, ⨆ (_ : r ≠ 0), E r :=
    iSup₂_le fun α hα => (hroot α).trans (le_iSup₂_of_le (α H) hα le_rfl)
  have hAB : Y ∈ A ⊔ B := by
    rw [← iSup_split (fun α => P₀.rootSpace α) (fun α => α H = 0),
      P₀.iSup_rootSpace_eq_lieAlgebra]
    exact hY
  obtain ⟨Y₁, hY₁, Y₂, hY₂, rfl⟩ := Submodule.mem_sup.mp hAB
  have hY₁₂ : Y₁ + Y₂ ∈ E 0 :=
    Module.End.mem_eigenspace_iff.mpr (by simpa only [adOp_apply, zero_smul] using sub_eq_zero.mpr hc)
  have hY₂₀ : Y₂ ∈ E 0 := by
    simpa using (E 0).sub_mem hY₁₂ (hA hY₁)
  have hdisjoint := iSupIndep_def.mp (Module.End.eigenspaces_iSupIndep (adOp (H : 𝔸))) 0
  have hzero := Submodule.disjoint_def.mp hdisjoint Y₂ hY₂₀ (hB hY₂)
  simpa only [hzero, add_zero] using hY₁

/-- In the minimal split component the split part of the parabolic determined by
a point is the common kernel of the positive roots vanishing at that point. -/
def ChamberPointRootKernelStatement : Prop :=
  ∀ (P₀ : ParabolicPair R) (hmin : P₀.IsMinimal) (H T : P₀.splitPart),
    (T : 𝔸) ∈ (P₀.chamberPointParabolic hmin H).splitPart ↔
      ∀ α ∈ P₀.positiveRoots, α H = 0 → α T = 0

theorem chamberPointRootKernel : ChamberPointRootKernelStatement (R := R) := by
  intro P₀ hmin H T
  rw [P₀.mem_chamberPointParabolic_splitPart hmin H]
  refine ⟨?_, fun hT => ⟨T.property, ?_⟩⟩
  · intro h α hα hαH
    obtain ⟨Y, hY, hYne⟩ := (P₀.rootSpace α).ne_bot_iff.mp hα.1.2
    obtain ⟨hYg, hev⟩ := P₀.mem_rootSpace.mp hY
    have hc : Commute (H : 𝔸) Y := sub_eq_zero.mp (by simpa [hαH] using hev H)
    have hs : α T • Y = 0 := (hev T).symm.trans (sub_eq_zero.mpr (h.2 Y hYg hc))
    exact (smul_eq_zero.mp hs).resolve_right hYne
  · intro Y hY hc
    have hle : (⨆ α : Module.Dual ℝ P₀.splitPart, ⨆ (_ : α H = 0), P₀.rootSpace α) ≤
        LinearMap.ker (adOp (T : 𝔸)) := by
      refine iSup₂_le fun α hαH Z hZ => LinearMap.mem_ker.mpr ?_
      have hev := (P₀.mem_rootSpace.mp hZ).2
      change (T : 𝔸) * Z - Z * (T : 𝔸) = 0
      rw [hev T]
      by_cases hZ₀ : Z = 0
      · simp [hZ₀]
      by_cases hα₀ : α = 0
      · simp [hα₀]
      have hroot : P₀.IsRoot α := ⟨hα₀, (P₀.rootSpace α).ne_bot_iff.mpr ⟨Z, hZ, hZ₀⟩⟩
      rcases lt_trichotomy (α P₀.regularElement) 0 with hneg | hzero | hpos
      · have hnegRoot : -α ∈ P₀.positiveRoots :=
          ⟨⟨neg_ne_zero.mpr hα₀, P₀.rootSpace_neg_ne_bot hroot.2⟩, by simpa using hneg⟩
        have hval := hT (-α) hnegRoot (by simp [hαH])
        have hαT : α T = 0 := by simpa using hval
        rw [hαT, zero_smul]
      · have hreg := hev P₀.regularElement
        rw [hzero, zero_smul] at hreg
        have hcomm := P₀.regular_spec Z (P₀.mem_rootSpace.mp hZ).1 (sub_eq_zero.mp hreg) T T.property
        exact (hev T).symm.trans (sub_eq_zero.mpr hcomm)
      · rw [hT α ⟨hroot, hpos⟩ hαH, zero_smul]
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle (P₀.mem_iSup_rootSpace_vanishing hY hc)))

/-- A nonzero complementary chamber direction is strictly positive on a root of
the minimal pair that vanishes at the chosen point. -/
theorem exists_positive_vanishingRoot_of_splitProj_eq_zero (hmin : P₀.IsMinimal)
    {H T : P₀.splitPart} (hT₀ : T ≠ 0)
    (hproj : (P₀.chamberPointParabolic hmin H).splitProj (T : 𝔸) = 0)
    (hT : ∀ α ∈ P₀.positiveRoots, α H = 0 → 0 ≤ α T) :
    ∃ α ∈ P₀.positiveRoots, α H = 0 ∧ 0 < α T := by
  by_contra! h
  have hmem := (chamberPointRootKernel P₀ hmin H T).mpr
    (fun α hα hαH => le_antisymm (h α hα hαH) (hT α hα hαH))
  exact hT₀ (Subtype.ext (((P₀.chamberPointParabolic hmin H).splitProj_of_mem hmem).symm.trans hproj))

end Langlands.RealReductive.ParabolicPair
