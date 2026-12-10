import Langlands.Representation.Archimedean.CoverOppositeAmbientRegular
import Langlands.Representation.RealReductive.MinimalParabolicPairExistence
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive

/-! # Minimal refinements of a parabolic pair -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

open private exists_regular_in_splitSubmodule from
  Langlands.Representation.RealReductive.MinimalParabolicPairExistence
open private mem_ambientSplitWeightSpace ambientSplitWeightSpace_decomposition
  dense_ne_zero_of_ne_zero commute_split_of_expUnit_of_weight_regular from
  Langlands.Representation.Archimedean.CoverOppositeAmbientRegular

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem exists_minimal_containing_splitPart :
    ∃ S : ParabolicPair R, S.IsMinimal ∧ P.splitPart ≤ S.splitPart := by
  let Eligible (a : Submodule ℝ 𝔸) : Prop :=
    P.splitPart ≤ a ∧ a ≤ R.lieAlgebra.toSubmodule ∧ (∀ X ∈ a, R.dagger X = X) ∧
      ∀ X ∈ a, ∀ Y ∈ a, X * Y = Y * X
  have hP : Eligible P.splitPart := ⟨le_rfl, P.splitPart_le, P.dagger_eq, P.commute⟩
  obtain ⟨a, ha⟩ := exists_maximal_of_wellFoundedGT Eligible ⟨P.splitPart, hP⟩
  obtain ⟨hincl, hlie, hdagger, hcomm⟩ := ha.1
  have hmax (X : 𝔸) (hX : X ∈ R.lieAlgebra) (hfix : R.dagger X = X)
      (hc : ∀ Y ∈ a, Y * X = X * Y) : X ∈ a := by
    let b := a ⊔ ℝ ∙ X
    have hb : Eligible b := by
      refine ⟨hincl.trans le_sup_left,
        sup_le hlie ((Submodule.span_singleton_le_iff_mem X _).mpr hX), ?_, ?_⟩
      · intro Y hY
        obtain ⟨Y₀, hY₀, tX, htX, rfl⟩ := Submodule.mem_sup.mp hY
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp htX
        rw [R.dagger.apply_add, R.dagger.apply_smul, hdagger Y₀ hY₀, hfix]
      · intro Y hY Z hZ
        obtain ⟨Y₀, hY₀, tX, htX, rfl⟩ := Submodule.mem_sup.mp hY
        obtain ⟨Z₀, hZ₀, sX, hsX, rfl⟩ := Submodule.mem_sup.mp hZ
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp htX
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hsX
        simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, hcomm Y₀ hY₀ Z₀ hZ₀,
          hc Y₀ hY₀, hc Z₀ hZ₀, smul_smul, mul_comm t s]
        abel
    exact ha.2 hb le_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self X))
  obtain ⟨H, hH, hregular⟩ := exists_regular_in_splitSubmodule R a hdagger hcomm
  let S : ParabolicPair R :=
    { splitPart := a
      splitPart_le := hlie
      dagger_eq := hdagger
      commute := hcomm
      mem_splitPart := fun X hX hfix hcenter => hmax X hX hfix fun Y hY =>
        (hcenter Y (hlie hY) (fun Z hZ => hcomm Z hZ Y hY)).symm
      regular := H
      regular_mem := hH
      regular_spec := fun Y _ hY => hregular Y hY }
  exact ⟨S, hmax, hincl⟩

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem exists_signPreservingRegular (H₀ : P.splitPart) :
    ∃ H : P.splitPart,
      (∀ α ≠ 0, P.ambientSplitWeightSpace α ≠ ⊥ → α H ≠ 0) ∧
      (∀ α, P.ambientSplitWeightSpace α ≠ ⊥ → 0 < α H₀ → 0 < α H) := by
  let T := {α | P.ambientSplitWeightSpace α ≠ ⊥ ∧ α ≠ 0}
  let U := {α | P.ambientSplitWeightSpace α ≠ ⊥ ∧ 0 < α H₀}
  have hfin := (ambientSplitWeightSpace_decomposition P).2
  have hT : T.Finite := hfin.subset fun _ h => h.1
  have hU : U.Finite := hfin.subset fun _ h => h.1
  let V : Set P.splitPart := ⋂ α ∈ T, {H | α H ≠ 0}
  have hV : Dense V := by
    let F (α : Module.Dual ℝ P.splitPart) : Set P.splitPart := {H | α H ≠ 0}
    change Dense (⋂ α ∈ T, F α)
    rw [← Set.sInter_image]
    refine (hT.image F).dense_sInter ?_ ?_
    · rintro _ ⟨α, _, rfl⟩
      exact (isClosed_eq α.continuous_of_finiteDimensional continuous_const).isOpen_compl
    · rintro _ ⟨α, hα, rfl⟩
      exact dense_ne_zero_of_ne_zero P hα.2
  let O : Set P.splitPart := ⋂ α ∈ U, {H | 0 < α H}
  have hO : IsOpen O := hU.isOpen_biInter fun α _ =>
    isOpen_lt continuous_const α.continuous_of_finiteDimensional
  have hH₀ : H₀ ∈ O := Set.mem_iInter₂.mpr fun _ hα => hα.2
  obtain ⟨H, hHO, hHV⟩ := hV.inter_open_nonempty O hO ⟨H₀, hH₀⟩
  exact ⟨H, fun α ha hs => Set.mem_iInter₂.mp hHV α ⟨hs, ha⟩,
    fun α hs ha => Set.mem_iInter₂.mp hHO α ⟨hs, ha⟩⟩

private theorem eigenspace_adOp_le_iSup_ambientSplitWeightSpace (H : P.splitPart) (eigenvalue : ℝ) :
    (adOp (H : 𝔸)).eigenspace eigenvalue ≤
      ⨆ α : Module.Dual ℝ P.splitPart, ⨆ (_ : α H = eigenvalue), P.ambientSplitWeightSpace α := by
  let A := adOp (H : 𝔸)
  let V := ⨆ α : Module.Dual ℝ P.splitPart, ⨆ (_ : α H = eigenvalue), P.ambientSplitWeightSpace α
  let W := ⨆ α : Module.Dual ℝ P.splitPart, ⨆ (_ : α H ≠ eigenvalue), P.ambientSplitWeightSpace α
  have hweight (α : Module.Dual ℝ P.splitPart) : P.ambientSplitWeightSpace α ≤
      A.eigenspace (α H) := fun x hx =>
    Module.End.mem_eigenspace_iff.mpr ((mem_ambientSplitWeightSpace P).mp hx H)
  have hV : V ≤ A.eigenspace eigenvalue := by
    refine iSup_le fun α => iSup_le fun h => ?_
    exact h ▸ hweight α
  have hW : W ≤ ⨆ μ ∈ {μ : ℝ | μ ≠ eigenvalue}, A.eigenspace μ :=
    iSup_le fun α => iSup_le fun h => (hweight α).trans (le_iSup₂
      (f := fun μ (_ : μ ∈ {μ : ℝ | μ ≠ eigenvalue}) => A.eigenspace μ) (α H) h)
  have hVW : V ⊔ W = ⊤ := by
    apply top_unique
    rw [← (ambientSplitWeightSpace_decomposition P).1]
    refine iSup_le fun α => ?_
    by_cases h : α H = eigenvalue
    · exact (le_iSup₂ (f := fun α (_ : α H = eigenvalue) => P.ambientSplitWeightSpace α)
        α h).trans le_sup_left
    · exact (le_iSup₂ (f := fun α (_ : α H ≠ eigenvalue) => P.ambientSplitWeightSpace α)
        α h).trans le_sup_right
  intro x hx
  have hxVW : x ∈ V ⊔ W := hVW ▸ Submodule.mem_top
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hxVW
  have hwA : w ∈ A.eigenspace eigenvalue := by
    have := (A.eigenspace eigenvalue).sub_mem hx (hV hv)
    rwa [add_sub_cancel_left] at this
  have hdis : Disjoint (A.eigenspace eigenvalue) (⨆ μ ∈ {μ : ℝ | μ ≠ eigenvalue}, A.eigenspace μ) :=
    A.eigenspaces_iSupIndep.disjoint_biSup (show eigenvalue ∉ {μ : ℝ | μ ≠ eigenvalue} from not_not_intro rfl)
  have hw0 := (Submodule.disjoint_def.mp hdis) w hwA (hW hw)
  simpa only [hw0, add_zero] using hv

/-- A minimal refinement enlarges the split component and the nilradical. -/
def ParabolicPair.IsMinimalRefinement (S : ParabolicPair R) : Prop :=
  S.IsMinimal ∧ P.splitPart ≤ S.splitPart ∧ P.nilradical ≤ S.nilradical

/-- Every parabolic pair admits a minimal refinement. -/
theorem exists_minimal_refinement :
    ∃ S : ParabolicPair R, P.IsMinimalRefinement S := by
  obtain ⟨S₀, hmin, hincl⟩ := exists_minimal_containing_splitPart P
  let H₀ : S₀.splitPart := ⟨P.regular, hincl P.regular_mem⟩
  obtain ⟨H, hH, hsign⟩ := exists_signPreservingRegular S₀ H₀
  let S : ParabolicPair R :=
    { S₀ with
      regular := H
      regular_mem := H.property
      regular_spec := fun x _ hx Y hY => by
        let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
        have h := (show Commute (H : 𝔸) x from hx).exp_left
        exact (commute_split_of_expUnit_of_weight_regular S₀ H hH
          (by rwa [coe_expUnit]) ⟨Y, hY⟩).eq }
  refine ⟨S, hmin, hincl, ?_⟩
  refine iSup_le fun α => iSup_le fun hα x hx => S.contractLie_le_nilradical ?_
  obtain ⟨hxLie, hxRoot⟩ := (P.mem_rootSpace).mp hx
  refine ⟨hxLie, ?_⟩
  have hxE : x ∈ (adOp (H₀ : 𝔸)).eigenspace (α P.regularElement) :=
    Module.End.mem_eigenspace_iff.mpr (hxRoot P.regularElement)
  have hcontract : (⨆ β : Module.Dual ℝ S₀.splitPart,
      ⨆ (_ : β H₀ = α P.regularElement), S₀.ambientSplitWeightSpace β) ≤
        contractionSpace S.regularUnit := by
    refine iSup_le fun β => iSup_le fun hβ y hy => ?_
    by_cases hy₀ : y = 0
    · exact hy₀ ▸ (contractionSpace S.regularUnit).zero_mem
    have hne : S₀.ambientSplitWeightSpace β ≠ ⊥ := by
      intro he
      rw [he] at hy
      exact hy₀ ((Submodule.mem_bot ℝ).mp hy)
    have hpos : 0 < β H := hsign β hne (hβ.symm ▸ hα.2)
    exact mem_contractionSpace_expUnit_of_sub_eq_smul
      ((mem_ambientSplitWeightSpace S₀).mp hy H) hpos
  exact hcontract (eigenspace_adOp_le_iSup_ambientSplitWeightSpace S₀ H₀ _ hxE)

end Langlands.RealReductive
