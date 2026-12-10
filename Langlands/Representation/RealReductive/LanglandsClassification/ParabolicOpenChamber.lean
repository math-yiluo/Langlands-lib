import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicRootSpaceSpan

/-!
# A parabolic pair from a vector in its open chamber

The zero and positive adjoint eigenspaces of such a vector recover the
Levi Lie algebra and the nilradical. The split part is then recovered
from the center of the Levi Lie algebra.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

variable (P : ParabolicPair R)

theorem lieAdEigenspace_eq_iSup_rootSpace (H : P.splitPart) (μ : ℝ) :
    R.lieAlgebra.toSubmodule ⊓ (adOp (H : 𝔸)).eigenspace μ =
      ⨆ (α : Module.Dual ℝ P.splitPart) (_ : α H = μ), P.rootSpace α := by
  let E (v : ℝ) := (adOp (H : 𝔸)).eigenspace v
  have hE (α : Module.Dual ℝ P.splitPart) : P.rootSpace α ≤ E (α H) := by
    intro X hX
    exact Module.End.mem_eigenspace_iff.mpr ((P.mem_rootSpace.mp hX).2 H)
  let S := ⨆ (α : Module.Dual ℝ P.splitPart) (_ : α H = μ), P.rootSpace α
  let T := ⨆ (α : Module.Dual ℝ P.splitPart) (_ : α H ≠ μ), P.rootSpace α
  have hS : S ≤ E μ := iSup₂_le fun α hα => hα ▸ hE α
  refine le_antisymm ?_ (le_inf ?_ hS)
  · intro X hX
    have hST : S ⊔ T = R.lieAlgebra.toSubmodule :=
      (iSup_split (fun α => P.rootSpace α) (fun α => α H = μ)).symm.trans (parabolicRootSpaceSpan P)
    have hSum : X ∈ S ⊔ T := hST.symm ▸ hX.1
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hSum
    have hT : T ≤ ⨆ (v : ℝ) (_ : v ≠ μ), E v :=
      iSup₂_le fun α hα => (hE α).trans (le_iSup₂ (f := fun v (_ : v ≠ μ) => E v) (α H) hα)
    have hyE : y ∈ E μ := by
      have h := (E μ).sub_mem hX.2 (hS hx)
      rwa [add_sub_cancel_left] at h
    have hyZero : y = 0 :=
      Submodule.disjoint_def.mp ((Module.End.eigenspaces_iSupIndep (adOp (H : 𝔸))) μ)
        y hyE (hT hy)
    simpa only [hyZero, add_zero] using hx
  · exact iSup₂_le fun _ _ _ hX => (P.mem_rootSpace.mp hX).1

theorem iSup_positiveLieAdEigenspace_eq (H : P.splitPart) :
    (⨆ (μ : ℝ) (_ : 0 < μ), R.lieAlgebra.toSubmodule ⊓ (adOp (H : 𝔸)).eigenspace μ) =
      ⨆ (α : Module.Dual ℝ P.splitPart) (_ : 0 < α H), P.rootSpace α := by
  simp_rw [P.lieAdEigenspace_eq_iSup_rootSpace H]
  refine le_antisymm (iSup₂_le fun μ hμ => iSup₂_le fun α hα => ?_) ?_
  · exact le_iSup₂ (f := fun α (_ : 0 < α H) => P.rootSpace α) α (hα.symm ▸ hμ)
  · apply iSup₂_le
    intro α hα
    exact (le_iSup₂ (f := fun β (_ : β H = α H) => P.rootSpace β) α rfl).trans
      (le_iSup₂ (f := fun μ (_ : 0 < μ) => ⨆ β, ⨆ (_ : β H = μ), P.rootSpace β) (α H) hα)

theorem root_eval_pos_or_neg_of_openChamber {H : P.splitPart}
    (hH : ∀ α ∈ P.positiveRoots, 0 < α H) {α : Module.Dual ℝ P.splitPart}
    (hα : P.IsRoot α) : (α ∈ P.positiveRoots ∧ 0 < α H) ∨ (α ∈ P.negativeRoots ∧ α H < 0) := by
  rcases lt_or_gt_of_ne (P.isRoot_apply_regularElement_ne_zero hα) with hNeg | hPos
  · have hNegRoot : -α ∈ P.positiveRoots :=
      ⟨P.isRoot_neg hα, by simpa only [LinearMap.neg_apply, neg_pos] using hNeg⟩
    right
    exact ⟨⟨hα, hNeg⟩, by simpa only [LinearMap.neg_apply, neg_pos] using hH _ hNegRoot⟩
  · exact Or.inl ⟨⟨hα, hPos⟩, hH α ⟨hα, hPos⟩⟩

theorem zeroRootSpace_eq_lieAdEigenspace_of_openChamber {H : P.splitPart}
    (hH : ∀ α ∈ P.positiveRoots, 0 < α H) :
    P.rootSpace 0 = R.lieAlgebra.toSubmodule ⊓ (adOp (H : 𝔸)).eigenspace 0 := by
  rw [P.lieAdEigenspace_eq_iSup_rootSpace]
  refine le_antisymm
    (le_iSup₂ (f := fun α (_ : α H = 0) => P.rootSpace α) 0 (LinearMap.zero_apply H))
    (iSup₂_le fun α hα => ?_)
  by_cases hZero : α = 0
  · simp only [hZero, le_refl]
  · by_cases hBot : P.rootSpace α = ⊥
    · rw [hBot]
      exact bot_le
    rcases P.root_eval_pos_or_neg_of_openChamber hH ⟨hZero, hBot⟩ with ⟨_, hPos⟩ | ⟨_, hNeg⟩
    · exact (hPos.ne' hα).elim
    · exact (hNeg.ne hα).elim

theorem nilradical_eq_positiveLieAdEigenspaces_of_openChamber {H : P.splitPart}
    (hH : ∀ α ∈ P.positiveRoots, 0 < α H) :
    P.nilradical = ⨆ (μ : ℝ) (_ : 0 < μ), R.lieAlgebra.toSubmodule ⊓ (adOp (H : 𝔸)).eigenspace μ := by
  rw [P.iSup_positiveLieAdEigenspace_eq]
  refine le_antisymm
    (iSup₂_le fun α hα => le_iSup₂ (f := fun β (_ : 0 < β H) => P.rootSpace β) α (hH α hα))
    (iSup₂_le fun α hα => ?_)
  by_cases hBot : P.rootSpace α = ⊥
  · rw [hBot]
    exact bot_le
  have hNe : α ≠ 0 := by
    intro h
    rw [h, LinearMap.zero_apply] at hα
    exact lt_irrefl _ hα
  rcases P.root_eval_pos_or_neg_of_openChamber hH ⟨hNe, hBot⟩ with ⟨hPos, _⟩ | ⟨_, hNeg⟩
  · exact le_iSup₂ (f := fun α (_ : α ∈ P.positiveRoots) => P.rootSpace α) α hPos
  · exact (lt_asymm hα hNeg).elim

private theorem splitPart_le_of_zeroRootSpace_eq {P P' : ParabolicPair R}
    (hZero : P.rootSpace 0 = P'.rootSpace 0) : P.splitPart ≤ P'.splitPart := by
  intro H hH
  refine P'.mem_splitPart H (P.splitPart_le hH) (P.dagger_eq H hH) (fun Y hLie hComm => ?_)
  have hY : Y ∈ P'.rootSpace 0 := P'.mem_rootSpace.mpr ⟨hLie, fun X => by
    rw [hComm X X.2, sub_self, LinearMap.zero_apply, zero_smul]⟩
  rw [← hZero] at hY
  have h := (P.mem_rootSpace.mp hY).2 ⟨H, hH⟩
  simpa only [Submodule.coe_mk, LinearMap.zero_apply, zero_smul, sub_eq_zero] using h

theorem zeroLeviSubgroup_eq_of_splitPart_eq {P P' : ParabolicPair R}
    (hSplit : P.splitPart = P'.splitPart) : P.zeroLeviSubgroup = P'.zeroLeviSubgroup := by
  have hLevi : P.leviSubgroup = P'.leviSubgroup := by
    ext g
    simp only [mem_leviSubgroup, hSplit]
  ext g
  change (∃ h : g ∈ P.leviSubgroup,
    ∀ χ : P.leviSubgroup →* ℝˣ, Continuous χ → χ ⟨g, h⟩ ^ 2 = 1) ↔
    (∃ h : g ∈ P'.leviSubgroup,
      ∀ χ : P'.leviSubgroup →* ℝˣ, Continuous χ → χ ⟨g, h⟩ ^ 2 = 1)
  rw [hLevi]

end ParabolicPair

/-- A vector in the open chambers of two pairs determines their common
split part, parabolic subgroup, and zero Levi subgroup. -/
def ParabolicOpenChamberDeterminesSubgroupsStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (P P' : ParabolicPair R) (H : P.splitPart) (H' : P'.splitPart),
    (∀ α ∈ P.positiveRoots, 0 < α H) → (∀ α' ∈ P'.positiveRoots, 0 < α' H') →
    (H : 𝔸) = (H' : 𝔸) →
    P.splitPart = P'.splitPart ∧ P.parabolicSubgroup = P'.parabolicSubgroup ∧
      P.zeroLeviSubgroup = P'.zeroLeviSubgroup

theorem parabolicOpenChamberDeterminesSubgroups :
    ParabolicOpenChamberDeterminesSubgroupsStatement R := by
  intro P P' H H' hH hH' hEq
  have hZero : P.rootSpace 0 = P'.rootSpace 0 := by
    rw [P.zeroRootSpace_eq_lieAdEigenspace_of_openChamber hH,
      P'.zeroRootSpace_eq_lieAdEigenspace_of_openChamber hH', hEq]
  have hNil : P.nilradical = P'.nilradical := by
    rw [P.nilradical_eq_positiveLieAdEigenspaces_of_openChamber hH,
      P'.nilradical_eq_positiveLieAdEigenspaces_of_openChamber hH', hEq]
  have hSplit : P.splitPart = P'.splitPart :=
    le_antisymm (ParabolicPair.splitPart_le_of_zeroRootSpace_eq hZero)
      (ParabolicPair.splitPart_le_of_zeroRootSpace_eq hZero.symm)
  have hParabolic : P.parabolicSubalgebra = P'.parabolicSubalgebra := by
    rw [ParabolicPair.parabolicSubalgebra, ParabolicPair.parabolicSubalgebra, hZero, hNil]
  refine ⟨hSplit, ?_, ParabolicPair.zeroLeviSubgroup_eq_of_splitPart_eq hSplit⟩
  ext g
  simp only [ParabolicPair.mem_parabolicSubgroup, hParabolic]

end Langlands.RealReductive
