import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAbsoluteRay

/-! # Transporting graded spectra to another split realization -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive ClassicalTits ClassicalWeight LiftScalar ArchimedeanFactors
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Pointwise Classical

namespace SmoothModel.WeylLift

variable {𝔸 G : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {S T : ParabolicPair R}
  (f : WeylLift T S) (D : RootSpectrum S)

private theorem push_direction {γ : Module.Dual ℝ T.splitPart} (hγ : γ ∈ T.rootDirections.roots) :
    T.mapDirection S f.split.symm γ ∈ S.rootDirections.roots := by
  obtain ⟨β, hb, rfl⟩ := hγ
  rw [ParabolicPair.mapDirection_rootRay _ hb]
  exact ⟨_, f.inverseLift.isRoot_split hb, rfl⟩

private theorem push_neg (γ : Module.Dual ℝ T.splitPart) :
    T.mapDirection S f.split.symm (-γ) = -T.mapDirection S f.split.symm γ := by
  simp [ParabolicPair.mapDirection, ParabolicPair.rootRay]

/-- Transport axes by the split equivalence, indexing the blocks by the
renormalized directions in the original spectrum. -/
def pullSpectrum : RootSpectrum T where
  axis γ := f.split (D.axis (T.mapDirection S f.split.symm γ))
  blocks γ := D.blocks (T.mapDirection S f.split.symm γ)
  nonzero _ h := f.split.map_ne_zero_iff.mpr (D.nonzero _ (f.push_direction h))
  axis_neg γ h := by rw [f.push_neg, D.axis_neg _ (f.push_direction h), map_neg]
  blocks_neg γ h := by rw [f.push_neg, D.blocks_neg _ (f.push_direction h)]

theorem pullSpectrum_trace (ht : D.TraceAxes) : (f.pullSpectrum D).TraceAxes := by
  intro γ hγ
  obtain ⟨c, hc, hd⟩ := ht _ (f.push_direction hγ)
  let r := |f.split.dualMap γ S.regularElement|⁻¹
  have hr : r ≠ 0 := by
    intro hz
    have he : T.mapDirection S f.split.symm γ = 0 := by
      change r • f.split.dualMap γ = 0
      rw [hz, zero_smul]
    obtain ⟨β, hb, he'⟩ := f.push_direction hγ
    have hx := S.rootRay_abs hb
    rw [he', he, LinearMap.zero_apply, abs_zero] at hx
    exact zero_ne_one hx
  have he : f.split.symm.dualMap (c • T.mapDirection S f.split.symm γ) = (c * r) • γ := by
    change f.split.symm.dualMap (c • r • f.split.dualMap γ) = _
    rw [map_smul, map_smul, smul_smul]
    congr 1
    ext X
    rw [LinearEquiv.dualMap_apply, LinearEquiv.dualMap_apply, LinearEquiv.apply_symm_apply]
  refine ⟨c * r, mul_ne_zero hc hr, ?_⟩
  rw [← he]
  exact f.traceDual_split hd

end SmoothModel.WeylLift

namespace ArchimedeanClassical

variable {n : ℕ} {κ : Kind} {L M N : Levi κ n} {K E : Type*} [RCLike K] [RCLike E]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S T U V : ParabolicPair R} {f : WeylLift T S} (hf : f.rep = 1)

namespace SplitMatrices

variable (g : SplitMatrices L S)

include hf g in
theorem along : SplitMatrices L T := by
  intro y hy
  have he := f.split_eq_ad (g.eval y)
  rw [hf, inv_one, R.ad_one, g.coe_eval hy] at he
  exact he ▸ (f.split (g.eval y)).property

theorem along_eval {y : Lattice n} (hy : y ∈ L.splitCenter) :
    (g.along hf).eval y = f.split (g.eval y) := by
  apply Subtype.ext
  rw [f.split_eq_ad, hf, inv_one, R.ad_one, g.coe_eval hy, (g.along hf).coe_eval hy]

variable {g}

theorem Spans.along (hs : g.Spans) : (g.along hf).Spans := by
  have he : (fun y : L.splitCenter => (g.along hf).eval y.val) =
      f.split.toLinearMap ∘ (fun y : L.splitCenter => g.eval y.val) :=
    funext fun y => g.along_eval hf y.property
  rw [Spans, he, Set.range_comp, ← Submodule.map_span, show _ = ⊤ from hs,
    Submodule.map_top]
  exact LinearMap.range_eq_top.mpr f.split.surjective

end SplitMatrices

namespace PinnedPath

variable {p q : Signed n} {F : Frame κ n E G} {a : WeylLift S U} {b : WeylLift U V}
  {w : WeylLift S V} (Z : PinnedPath L M N p q F a b w) (H : Paths L M N p q)
  (h : L.splitCenter = ⊤) (e : ℝˣ) (B : Weight n → WallBlock)

local notation "D" => Z.grading H e
local notation "Ξ" => RelativeGrading.spectrum D B

theorem degree_neg (β : Weight n) : (D).degree (-β) = (D).degree β := by
  change levelDegree L (-β) = levelDegree L β
  apply Subtype.ext
  simp [levelDegree]

include h in
theorem coroot_at {α : Lattice n} (hα : α ∈ positive κ n ∪ -positive κ n) :
    (e.val * (((D).degree (restrict L α)).val : ℝ)) •
      (f.pullSpectrum (Ξ).standard).axis (Z.root.rayAt f α) =
        (Z.root.matrices.along hf).eval α := by
  have hm : α ∈ L.splitCenter := by rw [h]; trivial
  have hs : restrict L α ∈ H.P.support := by
    rw [Path.support, H.weights.first]
    rcases Finset.mem_union.mp hα with hp | hn
    · exact Finset.mem_union_left _ (RootModel.restrict_positive h hp)
    · apply Finset.mem_union_right
      rw [Finset.mem_neg', ← map_neg]
      exact RootModel.restrict_positive h (Finset.mem_neg'.mp hn)
  rw [pullSpectrum, Z.root.matrices.along_eval hf hm]
  simp only [Z.root.rayAt_inverse Z.hL h f hα, ← map_smul]
  exact congrArg f.split (Z.coroot_axis H e B (baseLabel S) hm hs)

end PinnedPath
end ArchimedeanClassical
end Langlands.Endoscopy.GenericIntertwining
