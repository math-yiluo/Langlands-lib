import Langlands.Representation.RealReductive.WhittakerSplitDerivativesStatement
import Langlands.Representation.RealReductive.ChamberPointRootKernel
import Langlands.Representation.RealReductive.UnitaryCoefficientDerivative

/-! # Transferring Whittaker derivatives to the input vector -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open HilbertSmooth Module

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  (P : ParabolicPair R) (π : HilbertRepresentation.{v,b} G)

namespace SplitDerivatives

set_option maxHeartbeats 450000

local notation "V" => HilbertSmooth R π
local notation "𝔤" => R.lieAlgebra
local notation "dπ" => operator R π
local notation "𝒟" => Submodule.span ℂ (Set.range (word R π))

private theorem operator_smul (r : ℝ) (X : 𝔤) (x : V) :
    dπ (r • X) x = (r : ℂ) • dπ X x :=
  (toSmooth R π).injective (Subtype.ext (lieDerivativeFrechet_smul_left (toSmooth R π x).2 r X))

private theorem commutator (X Y : 𝔤) (x : V) :
    dπ ⁅X, Y⁆ x = dπ X (dπ Y x) - dπ Y (dπ X x) :=
  (toSmooth R π).injective (Subtype.ext (lieDerivativeFrechet_lie (toSmooth R π x).2 X Y))

private theorem word_append (w : List 𝔤) (X : 𝔤) :
    word R π (w ++ [X]) = (word R π w).comp (dπ X) := by
  induction w with
  | nil => rfl
  | cons Y w ih => rw [List.cons_append, word, ih, word]; rfl

private theorem comp_mem (X : 𝔤) {D : Module.End ℂ V} (hD : D ∈ 𝒟) :
    (dπ X).comp D ∈ 𝒟 ∧ D.comp (dπ X) ∈ 𝒟 := by
  induction hD using Submodule.span_induction with
  | mem D h =>
    obtain ⟨w, rfl⟩ := h
    exact ⟨Submodule.subset_span ⟨X :: w, rfl⟩, Submodule.subset_span ⟨w ++ [X], word_append π w X⟩⟩
  | zero => simp
  | add _ _ _ _ ha hb =>
    rw [LinearMap.comp_add, LinearMap.add_comp]
    exact ⟨(𝒟).add_mem ha.1 hb.1, (𝒟).add_mem ha.2 hb.2⟩
  | smul c _ _ h =>
    rw [LinearMap.comp_smul, LinearMap.smul_comp]
    exact ⟨(𝒟).smul_mem c h.1, (𝒟).smul_mem c h.2⟩

local notation "𝒲" => Dual ℂ (HilbertSmooth R π)

/-- The negative and zero root directions alone generate the same span on the dual. -/
private theorem derivatives_le (ω : 𝒲) (hω : ∀ X : 𝔤, (X : 𝔸) ∈ P.nilradical →
    ∃ z : ℂ, ω.comp (dπ X) = z • ω) (S : Submodule ℂ (Dual ℂ V)) (hS : ω ∈ S)
    (hneg : ∀ α : Dual ℝ P.splitPart, α = 0 ∨ -α ∈ P.positiveRoots →
      ∀ X : 𝔤, (X : 𝔸) ∈ P.rootSpace α → ∀ L ∈ S, L.comp (dπ X) ∈ S) :
    Submodule.span ℂ (Set.range fun w => ω.comp (word R π w)) ≤ S := by
  let C : Set (Submodule ℂ (Dual ℂ V)) := {U | ω ∈ U ∧
    ∀ α : Dual ℝ P.splitPart, α = 0 ∨ -α ∈ P.positiveRoots →
      ∀ X : 𝔤, (X : 𝔸) ∈ P.rootSpace α → ∀ L ∈ U, L.comp (dπ X) ∈ U}
  let T := sInf C
  have hT : T ∈ C := by
    constructor
    · exact Submodule.mem_sInf.mpr fun _ h => h.1
    · intro α ha X hx L hl
      exact Submodule.mem_sInf.mpr fun U h => h.2 α ha X hx L (Submodule.mem_sInf.mp hl U h)
  have hbase (Y : 𝔤) : ω.comp (dπ Y) ∈ T := by
    let f : 𝔤 →ₗ[ℝ] Dual ℂ V :=
      { toFun := fun X => ω.comp (dπ X)
        map_add' := by
          intro X Z
          ext x
          have he : dπ (X + Z) x = dπ X x + dπ Z x :=
            (toSmooth R π).injective (Subtype.ext (lieDerivativeFrechet_add_left
              (toSmooth R π x).2 X Z))
          simp only [LinearMap.comp_apply, he, map_add, LinearMap.add_apply]
        map_smul' := by
          intro r X
          ext x
          change ω (dπ (r • X) x) = r • ω (dπ X x)
          rw [operator_smul π, map_smul, Complex.coe_smul] }
    let W := (T.restrictScalars ℝ).comap f
    have hle : R.lieAlgebra.toSubmodule ≤ W.map R.lieAlgebra.toSubmodule.subtype := by
      refine le_trans P.iSup_rootSpace_eq_lieAlgebra.ge ?_
      refine iSup_le fun α => ?_
      by_cases hb : P.rootSpace α = ⊥
      · rw [hb]; exact bot_le
      intro A hA
      let X : 𝔤 := ⟨A, (P.mem_rootSpace.mp hA).1⟩
      refine ⟨X, show ω.comp (dπ X) ∈ T from ?_, rfl⟩
      by_cases hz : α = 0
      · exact hT.2 α (.inl hz) X hA ω hT.1
      have hr : P.IsRoot α := ⟨hz, hb⟩
      rcases lt_or_gt_of_ne (P.isRoot_apply_regularElement_ne_zero hr) with hn | hp
      · exact hT.2 α (.inr ⟨P.isRoot_neg hr, by simpa using hn⟩) X hA ω hT.1
      · have hx : (X : 𝔸) ∈ P.nilradical :=
          (le_iSup₂ (f := fun β (_ : β ∈ P.positiveRoots) => P.rootSpace β) α ⟨hr, hp⟩) hA
        obtain ⟨z, hz⟩ := hω X hx
        rw [hz]
        exact T.smul_mem z hT.1
    obtain ⟨X, hx, he⟩ := hle Y.property
    exact (show X = Y from Subtype.ext he) ▸ (show ω.comp (dπ X) ∈ T from hx)
  let U : Submodule ℂ (Dual ℂ V) :=
    { carrier := {L | L ∈ T ∧ ∀ Y : 𝔤, L.comp (dπ Y) ∈ T}
      zero_mem' := ⟨T.zero_mem, fun _ => by simp⟩
      add_mem' := fun h k => ⟨T.add_mem h.1 k.1, fun Y => by
        rw [LinearMap.add_comp]; exact T.add_mem (h.2 Y) (k.2 Y)⟩
      smul_mem' := fun c _ h => ⟨T.smul_mem c h.1, fun Y => by
        rw [LinearMap.smul_comp]; exact T.smul_mem c (h.2 Y)⟩ }
  have hU : U ∈ C := by
    refine ⟨⟨hT.1, hbase⟩, fun α ha X hx L hl => ⟨hT.2 α ha X hx L hl.1, fun Y => ?_⟩⟩
    have he : (L.comp (dπ X)).comp (dπ Y) =
        L.comp (dπ ⁅X,Y⁆) + (L.comp (dπ Y)).comp (dπ X) := by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.add_apply, commutator π, map_sub, sub_add_cancel]
    rw [he]
    exact T.add_mem (hl.2 _) (hT.2 α ha X hx _ (hl.2 Y))
  have htu : T ≤ U := sInf_le hU
  have hword (w : List 𝔤) (L : Dual ℂ V) (hl : L ∈ T) : L.comp (word R π w) ∈ T := by
    induction w generalizing L with
    | nil => exact hl
    | cons X w ih => rw [word]; exact ih (L.comp (dπ X)) ((htu hl).2 X)
  refine le_trans (b := T) (Submodule.span_le.mpr ?_) (sInf_le (show S ∈ C from ⟨hS, hneg⟩))
  rintro _ ⟨w, rfl⟩
  exact hword w ω hT.1

private def invSplit (H : P.splitPart) : Module.End ℂ V :=
  action R π (R.exp ⟨H, P.splitPart_le H.property⟩)⁻¹

private theorem commute_split {α : Dual ℝ P.splitPart} {X : 𝔤}
    (hx : (X : 𝔸) ∈ P.rootSpace α) (H : P.splitPart) (x : V) :
    dπ X (invSplit P π H x) = (Real.exp (α H) : ℂ) • invSplit P π H (dπ X x) := by
  let Y : 𝔤 := ⟨H, P.splitPart_le H.property⟩
  have hY : ⁅Y, X⁆ = α H • X := Subtype.ext ((P.mem_rootSpace.mp hx).2 H)
  have he : R.adjoint (R.exp Y) X = Real.exp (α H) • X := by
    simpa only [one_smul, one_mul] using adjoint_exp_smul_of_lie_eq_smul hY 1
  change dπ X (action R π (R.exp Y)⁻¹ x) =
    (Real.exp (α H) : ℂ) • action R π (R.exp Y)⁻¹ (dπ X x)
  rw [operator_action, inv_inv, he, operator_smul π, map_smul]

/-- The weights whose exponentials can be absorbed to the right of the split translate. -/
private def weights (ω : 𝒲) : AddSubmonoid (Dual ℝ P.splitPart) where
  carrier := {α : Dual ℝ P.splitPart | ∀ D : Module.End ℂ V, D ∈ 𝒟 →
    ∃ E : Module.End ℂ V, E ∈ 𝒟 ∧ ∀ (H : P.splitPart) (x : V),
    (Real.exp (α H) : ℂ) * ω (invSplit P π H (D x)) = ω (invSplit P π H (E x))}
  zero_mem' := by
    intro D hD
    exact ⟨D, hD, by simp⟩
  add_mem' := by
    intro α β hα hβ D hD
    obtain ⟨E, hE, he⟩ := hβ D hD
    obtain ⟨F, hF, hf⟩ := hα E hE
    refine ⟨F, hF, fun H x => ?_⟩
    rw [LinearMap.add_apply, Real.exp_add, Complex.ofReal_mul, mul_assoc, he, hf]

private theorem neg_simple_mem (ω : 𝒲) (hgen : ∀ α ∈ P.simpleRestrictedRoots,
    ∃ X : 𝔤, (X : 𝔸) ∈ P.rootSpace α ∧ ∃ z : ℂ, z ≠ 0 ∧ ω.comp (dπ X) = z • ω)
    (α : Dual ℝ P.splitPart) (hα : α ∈ P.simpleRestrictedRoots) : -α ∈ weights P π ω := by
  obtain ⟨X, hx, z, hz, he⟩ := hgen α hα
  intro D hD
  refine ⟨z⁻¹ • (dπ X).comp D, (𝒟).smul_mem _ (comp_mem π X hD).1, fun H x => ?_⟩
  have h := DFunLike.congr_fun he (invSplit P π H (D x))
  simp only [LinearMap.comp_apply, commute_split P π hx, map_smul,
    LinearMap.smul_apply, smul_eq_mul] at h
  simp only [LinearMap.neg_apply, Real.exp_neg, Complex.ofReal_inv, LinearMap.smul_apply,
    LinearMap.comp_apply, map_smul, smul_eq_mul]
  have hne : (Real.exp (α H) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [inv_mul_eq_iff_eq_mul₀ hne, mul_left_comm, h, inv_mul_cancel_left₀ hz]

private theorem neg_root_mem (ω : 𝒲) (hgen : ∀ α ∈ P.simpleRestrictedRoots,
    ∃ X : 𝔤, (X : 𝔸) ∈ P.rootSpace α ∧ ∃ z : ℂ, z ≠ 0 ∧ ω.comp (dπ X) = z • ω)
    (α : Dual ℝ P.splitPart) (hα : α = 0 ∨ -α ∈ P.positiveRoots) : α ∈ weights P π ω := by
  rcases hα with rfl | hp
  · exact (weights P π ω).zero_mem
  obtain ⟨n, hn⟩ := P.exists_sum_simpleRestrictedRoots hp
  rw [← neg_neg α, hn, ← Finset.sum_neg_distrib]
  apply (weights P π ω).sum_mem
  intro i _
  have h := (weights P π ω).nsmul_mem (neg_simple_mem P π ω hgen i.val i.property) (n i)
  simpa only [smul_neg] using h

private def transferable (ω : 𝒲) : Submodule ℂ (Dual ℂ V) where
  carrier := {L : Dual ℂ V | ∃ D : Module.End ℂ V, D ∈ 𝒟 ∧ ∀ (H : P.splitPart) (x : V),
    L (invSplit P π H x) = ω (invSplit P π H (D x))}
  zero_mem' := ⟨0, (𝒟).zero_mem, by simp⟩
  add_mem' := by
    rintro L M ⟨D, hD, h⟩ ⟨E, hE, k⟩
    refine ⟨D + E, (𝒟).add_mem hD hE, fun H x => ?_⟩
    rw [LinearMap.add_apply, h, k, LinearMap.add_apply, map_add, map_add]
  smul_mem' := by
    rintro c L ⟨D, hD, h⟩
    refine ⟨c • D, (𝒟).smul_mem c hD, fun H x => ?_⟩
    rw [LinearMap.smul_apply, h, LinearMap.smul_apply, map_smul, map_smul]

private theorem all_transferable (ω : 𝒲) (hω : ∀ X : 𝔤, (X : 𝔸) ∈ P.nilradical →
    ∃ z : ℂ, ω.comp (dπ X) = z • ω) (hgen : ∀ α ∈ P.simpleRestrictedRoots,
    ∃ X : 𝔤, (X : 𝔸) ∈ P.rootSpace α ∧ ∃ z : ℂ, z ≠ 0 ∧ ω.comp (dπ X) = z • ω) :
    Submodule.span ℂ (Set.range fun w => ω.comp (word R π w)) ≤ transferable P π ω := by
  apply derivatives_le P π ω hω
  · exact ⟨word R π [], Submodule.subset_span (Set.mem_range_self _), fun _ _ => rfl⟩
  rintro α ha X hx L ⟨D, hD, he⟩
  obtain ⟨E, hE, h⟩ := neg_root_mem P π ω hgen α ha _ (comp_mem π X hD).2
  refine ⟨E, hE, fun H x => ?_⟩
  rw [LinearMap.comp_apply, commute_split P π hx, map_smul, he, smul_eq_mul]
  exact h H x

end SplitDerivatives

/-- Transferring arbitrary Whittaker derivatives on inverse split translates. -/
theorem whittakerSplitDerivatives : WhittakerSplitDerivatives.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P π ω hω hgen L hL
  exact SplitDerivatives.all_transferable P π ω hω hgen hL

end Langlands.RealReductive.ParabolicPair
