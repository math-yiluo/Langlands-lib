import Langlands.Representation.RealReductive.VoganNormalizerRoots
import Langlands.Representation.RealReductive.ParabolicRefinement
import Langlands.Representation.RealReductive.IwasawaOppositeCell

/-! # Compact normalizer and a chamber selected by two split directions -/

noncomputable section
namespace Langlands.RealReductive.ParabolicPair
open private exists_small_splitPerturbation from Langlands.Representation.RealReductive.ParabolicRefinement
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R)
local notation "V" => Module.Dual ℝ P.splitPart

/-- A split direction followed by the original chamber determines a regular direction. -/
theorem exists_lexRegular (H : P.splitPart) :
    ∃ L : P.splitPart,
      (∀ X ∈ R.lieAlgebra, (L : A) * X = X * L → ∀ Y ∈ P.splitPart, Y * X = X * Y) ∧
      ∀ α : V, P.IsRoot α → (0 < α L ↔ 0 < α H ∨ α H = 0 ∧ 0 < α P.regularElement) := by
  obtain ⟨ε,_,he⟩ := exists_small_splitPerturbation P H P.regularElement
  let L := H + ε • P.regularElement
  refine ⟨L,?_,fun α ha => (he α ha.2).2⟩
  intro X hX hx Y hY
  have hx0 : X ∈ ⨆ (α : V) (_ : α L = 0), P.rootSpace α := by
    rw [← P.lieAdEigenspace_eq_iSup_rootSpace]
    refine ⟨hX,Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [adOp_apply,hx,sub_self,zero_smul]
  have hle : (⨆ (α : V) (_ : α L = 0), P.rootSpace α) ≤ P.rootSpace 0 := by
    refine iSup₂_le fun α hα => ?_
    by_cases hb : P.rootSpace α = ⊥
    · rw [hb]; exact bot_le
    have hz : α = 0 := by
      by_contra hn
      exact P.isRoot_apply_regularElement_ne_zero ⟨hn,hb⟩ (((he α hb).1.mp hα).2)
    rw [hz]
  have hm := (P.mem_rootSpace.mp (hle hx0)).2 ⟨Y,hY⟩
  rw [LinearMap.zero_apply,zero_smul,sub_eq_zero] at hm
  exact hm

/-- Chamber in which the sign at `H` takes priority and the defining regular
element breaks ties. The split part and its compact normalizer stay unchanged. -/
def lexChamber (H : P.splitPart) : ParabolicPair R :=
  { P with
    regular := (P.exists_lexRegular H).choose
    regular_mem := (P.exists_lexRegular H).choose.property
    regular_spec := (P.exists_lexRegular H).choose_spec.1 }

theorem lexChamber_positive (H : P.splitPart) {α : V} (ha : P.IsRoot α) :
    0 < α (P.lexChamber H).regularElement ↔ 0 < α H ∨ α H = 0 ∧ 0 < α P.regularElement :=
  (P.exists_lexRegular H).choose_spec.2 α ha

theorem map_ad_rootSpace_le (k : P.compactWeylNormalizer) (α : V) :
    (P.rootSpace α).map (R.ad (k.val : G)) ≤ P.rootSpace (P.compactRootAction k α) := by
  rintro _ ⟨X,hx,rfl⟩
  let Y : R.lieAlgebra := ⟨X,(P.mem_rootSpace.mp hx).1⟩
  have he := P.compactRootAction_mem k (Y := Y) hx
  rw [R.ad_apply]
  rw [R.coe_adjoint_apply] at he
  exact he

/-- For an inner type group the compact normalizer preserving the positive
roots lies in the zero Levi. -/
theorem mem_zeroLevi_of_positive (hR : R.IsInnerType) (k : P.compactWeylNormalizer)
    (hk : ∀ α ∈ P.positiveRoots, 0 < P.compactRootAction k α P.regularElement) :
    (k.val : G) ∈ P.zeroLeviSubgroup := by
  apply P.mem_zeroLeviSubgroup_of_mem_inducing k.val.property
  apply P.leviSubgroup_le_inducingSubgroup
  apply P.mem_leviSubgroup_of_mem_maximalCompact adjointTorusCentralizerStatement hR k.val.property
  apply P.mem_parabolicSubgroup.mpr
  have hb : Function.Bijective (R.ad (k.val : G)) := by
    have hl : Function.LeftInverse (R.ad (k.val : G)⁻¹) (R.ad (k.val : G)) := by
      intro X; rw [← R.ad_mul,inv_mul_cancel,R.ad_one]
    have hr : Function.RightInverse (R.ad (k.val : G)⁻¹) (R.ad (k.val : G)) := by
      intro X; rw [← R.ad_mul,mul_inv_cancel,R.ad_one]
    exact ⟨hl.injective,hr.surjective⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((LinearEquiv.ofBijective _ hb).finrank_map_eq _)
  rw [parabolicSubalgebra,Submodule.map_sup,nilradical,Submodule.map_iSup]
  refine sup_le_sup ?_ (iSup_le fun α => ?_)
  · simpa only [map_zero] using P.map_ad_rootSpace_le k 0
  · rw [Submodule.map_iSup]
    exact iSup_le fun ha => (P.map_ad_rootSpace_le k α).trans (le_iSup₂
      (f := fun β (_ : β ∈ P.positiveRoots) => P.rootSpace β) _
      ⟨P.compactRootAction_isRoot k ha.1,hk α ha⟩)

/-- For a normalizer element fixing `H`, it suffices to test positivity on
roots vanishing at `H`. -/
theorem mem_zeroLevi_of_singular_positive (hR : R.IsInnerType) (k : P.compactWeylNormalizer)
    (H : P.splitPart) (hf : P.compactSplitAction k H = H)
    (hk : ∀ α ∈ P.positiveRoots, α H = 0 → 0 < P.compactRootAction k α P.regularElement) :
    (k.val : G) ∈ P.zeroLeviSubgroup := by
  apply (P.lexChamber H).mem_zeroLevi_of_positive hR k
  intro α ha
  have hr : P.IsRoot α := ha.1
  have he : P.compactRootAction k α H = α H := by
    exact (P.compactRootAction_apply k α H).trans (congrArg α ((P.compactSplitAction k).symm_apply_eq.mpr hf.symm))
  apply (P.lexChamber_positive H (P.compactRootAction_isRoot k hr)).mpr
  rw [he]
  rcases (P.lexChamber_positive H hr).mp ha.2 with hp|⟨hz,hp⟩
  · exact .inl hp
  · exact .inr ⟨hz,hk α ⟨hr,hp⟩ hz⟩

end Langlands.RealReductive.ParabolicPair
