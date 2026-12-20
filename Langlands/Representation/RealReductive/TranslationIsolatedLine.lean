import Langlands.Representation.RealReductive.ParabolicSplitSpectrum
import Langlands.Representation.RealReductive.TranslationBottomSummand
import Langlands.Representation.RealReductive.LimitDownwardTranslation

/-! # Translation by an isolated lowest weight line -/
noncomputable section
set_option autoImplicit false
open Langlands.Archimedean
open scoped TensorProduct Langlands.RealReductive
open private compact_stable from Langlands.Representation.RealReductive.JacquetTranslationCompact
namespace Langlands.RealReductive.GKModule
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w s i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
  {ht : R.IsCompactCartan t} {hΔ : R.IsPositiveSystem t Δ}
  {seed η : t →ₗ[ℝ] ℂ} {F : GKModule.{u,v,s} R}
local notation "χ" => R.compactCartanCentralCharacter ht hΔ

/-- In a module spanned by weights, a multiplicity-one weight with no
immediate predecessor by a positive root and no other weight contributing
to the same shifted central character. -/
def IsIsolatedBottomLine (F : GKModule.{u,v,s} R) {t : LieSubalgebra ℝ R.lieAlgebra}
    {Δ : Set (t →ₗ[ℝ] ℂ)} (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (seed η : t →ₗ[ℝ] ℂ) : Prop :=
  (⨆ γ : t →ₗ[ℝ] ℂ, R.compactCartanWeightSpace F.lieAction γ) = ⊤ ∧
  (∃ f : F.Space, f ≠ 0 ∧ R.compactCartanWeightSpace F.lieAction η = ℂ ∙ f) ∧
  (∀ α ∈ Δ, R.compactCartanWeightSpace F.lieAction (η + -α) = ⊥) ∧
  ∀ γ, R.compactCartanWeightSpace F.lieAction γ ≠ ⊥ →
    R.compactCartanCentralCharacter ht hΔ (seed + γ) =
      R.compactCartanCentralCharacter ht hΔ (seed + η) → γ = η

variable [FiniteDimensional ℂ F.Space]

theorem IsIsolatedBottomLine.disjoint_block_eq_bot (h : F.IsIsolatedBottomLine ht hΔ seed η)
    (X : GKModule.{u,v,w} R) (hX : HasSpecifiedInfinitesimalCharacter R X.lieAction (χ seed))
    (W : GKStableSubspaces F.compactAction F.lieAction)
    (hd : Disjoint (R.compactCartanWeightSpace F.lieAction η) W.val) :
    generalizedEigenspace (X.tensor (F.ofStable W)).lieAction (χ (seed + η)) = ⊥ := by
  let E := F.ofStable W
  let : FiniteDimensional ℂ E.Space := inferInstanceAs (FiniteDimensional ℂ W.val)
  obtain ⟨I, _, b, wt, hb⟩ := R.exists_basis_of_compactCartanWeightSpaces_span F.lieAction h.1
  have hW (Y : t) (x : F.Space) (hx : x ∈ W.val) :
      F.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) x ∈ W.val := W.property.2 _ _ hx
  have hs := (R.compactCartanWeightSpaces_of_subquotient b wt hb hW (e := E.lieAction)
    LinearMap.id Function.surjective_id (fun _ _ => rfl)).1
  have hspan : (⨆ γ : t →ₗ[ℝ] ℂ, R.compactCartanWeightSpace E.lieAction γ) = ⊤ :=
    top_unique (hs ▸ iSup_le fun i => le_iSup _ (wt i))
  by_contra hn
  obtain ⟨γ, hγ, he⟩ := R.exists_weight_of_tensorBlock ht hΔ seed X.lieAction E.lieAction
    hX hspan (χ (seed + η)) hn
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hγ
  have hv' : W.val.subtype v ∈ R.compactCartanWeightSpace F.lieAction γ := by
    apply R.mem_compactCartanWeightSpace.mpr
    intro Y
    exact congrArg Subtype.val (R.mem_compactCartanWeightSpace.mp hv Y)
  have heq := h.2.2.2 γ (fun hz => hv₀ (Subtype.ext ((Submodule.mem_bot ℂ).mp (hz ▸ hv')))) he.symm
  rw [heq] at hv'
  exact hv₀ (Subtype.ext (Submodule.disjoint_def.mp hd (W.val.subtype v) hv' (Subtype.property (v : W.val))))

variable [ConnectedSpace G]

/-- The isolated line generates a finite irreducible bottom summand, even
when the other weights are not positive-root shifts of its weight. -/
theorem IsIsolatedBottomLine.cyclic_spec (h : F.IsIsolatedBottomLine ht hΔ seed η)
    {f : F.Space} (hf : f ≠ 0) (hl : R.compactCartanWeightSpace F.lieAction η = ℂ ∙ f) :
    (F.ofStable (F.cyclicStable f)).IsIrreducible ∧
    ∃ v, R.IsCompactCartanBottomVector Δ η (F.ofStable (F.cyclicStable f)).lieAction v := by
  let S := F.cyclicStable f
  let D := F.ofStable S
  let : FiniteDimensional ℂ D.Space := inferInstanceAs (FiniteDimensional ℂ S.val)
  let v : D.Space := ⟨f, mem_cyclicLieSubmodule F.lieAction f⟩
  have hv : v ≠ 0 := fun he => hf (congrArg Subtype.val he)
  have hw : f ∈ R.compactCartanWeightSpace F.lieAction η := hl.symm ▸ Submodule.mem_span_singleton_self f
  have hvw : v ∈ R.compactCartanWeightSpace D.lieAction η := by
    apply R.mem_compactCartanWeightSpace.mpr
    exact fun Y => Subtype.ext (R.mem_compactCartanWeightSpace.mp hw Y)
  have hk (α) (hα : α ∈ Δ) (Y) (hY : Y ∈ R.rootSpace t (-α)) : D.lieAction Y v = 0 := by
    have hm := R.mem_compactCartanWeightSpace_root_apply hw hY
    exact Subtype.ext ((Submodule.mem_bot ℂ).mp ((h.2.2.1 α hα) ▸ hm))
  have hc : cyclicLieSubmodule D.lieAction v = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨z,hz⟩ := (show S.val.subtype x ∈ cyclicLieSubmodule F.lieAction f from Subtype.property (x : S.val))
    refine ⟨z, Subtype.ext ?_⟩
    exact (lift_apply_map_of_intertwines D.lieAction F.lieAction S.val.subtype
      (fun _ _ => rfl) z v).trans hz
  obtain ⟨hs, hline⟩ := R.compactCartanWeightSpaces_of_cyclic_lowestWeight ht hΔ hvw hk hc
  refine ⟨⟨nontrivial_of_ne v 0 hv, fun W _ hW => ?_⟩, v, hv, hs, hline⟩
  rw [← hc]
  exact R.cyclicLieSubmodule_simple_of_weightLine ht D.lieAction hs.1 hline W hW (hc.symm ▸ le_top)

set_option maxHeartbeats 900000 in
/-- A finite-dimensional factor with an isolated lowest line can be replaced
in translation by a Hilbert bottom factor in the same carrier universe. -/
theorem IsIsolatedBottomLine.exists_translation_factor (h : F.IsIsolatedBottomLine ht hΔ seed η)
    (X : GKModule.{u,v,s} R) (hI : R.IsInnerType)
    (hX : HasSpecifiedInfinitesimalCharacter R X.lieAction (χ seed)) :
    ∃ E : HilbertRepresentation.{v,s} G, R.IsHilbertBottomFactor Δ η E ∧
      (X.translation F (χ (seed + η)) hI).IsEquivalent
        (X.translation (hilbertGKModule R E) (χ (seed + η)) hI) := by
  obtain ⟨f, hf, hl⟩ := h.2.1
  let S := F.cyclicStable f
  let : FiniteDimensional ℂ (F.ofStable S).Space := inferInstanceAs (FiniteDimensional ℂ S.val)
  obtain ⟨hi, v, hv⟩ := h.cyclic_spec hf hl
  obtain ⟨E,hE,he⟩ := RealReductiveGroup.exists_hilbertBottomFactor_of_irreducible.{u,v,s,s}
    hI ht hΔ (X := F.ofStable S) hi hv
  obtain ⟨C,hSC,hC⟩ := R.exists_complexLieAlgebra_invariant_complement ht F.lieAction h.1 S.val S.property.2
  let W : GKStableSubspaces F.compactAction F.lieAction := ⟨C, compact_stable R F C hC, hC⟩
  have hd : Disjoint (R.compactCartanWeightSpace F.lieAction η) W.val := by
    rw [hl]
    exact hSC.disjoint.mono_left ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_cyclicLieSubmodule _ _))
  have h₀ := X.translation_equivalent_of_compl_eq_bot (χ (seed + η)) hI F S W hSC
    (h.disjoint_block_eq_bot X hX W hd)
  exact ⟨E,hE,h₀.symm.trans ((isEquivalent_refl X).translation he _ hI)⟩

end Langlands.RealReductive.GKModule
