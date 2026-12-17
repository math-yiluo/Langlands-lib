import Langlands.Geometry.Perverse.WeilWeights
import WeilConjectures.DeligneLaumon.Reduction.DirectImage
import WeilConjectures.WeilSheaf.LowerShriekPackage

/-! # Purity under duality, shifts and proper direct images -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj CategoryTheory.Pretriangulated.Opposite

namespace Langlands.Geometry.Perverse

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
  {K L : WeilComplex k ℓ X} {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ}

lemma WeilPure.of_iso (h : WeilPure ι w K) (e : K ≅ L) : WeilPure ι w L := by
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X ↘ Spec (.of k))
  exact ⟨h.1.of_iso e, WeilComplex.IsMixedOfWeightsAtMost.of_iso
    ((WeilComplex.verdierDual k ℓ X).mapIso e.symm.op) h.2⟩

lemma weilPure_dual_iff (K : WeilComplex k ℓ X) :
    WeilPure ι (-w) (weilDual K) ↔ WeilPure ι w K := by
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X ↘ Spec (.of k))
  obtain ⟨e⟩ := WeilComplex.nonempty_iso_verdierDual_rightOp_comp_verdierDual k ℓ X
  have d : K ≅ weilDual (weilDual K) := e.app K
  unfold WeilPure WeilWeightGE
  rw [neg_neg]
  exact ⟨fun h ↦ ⟨h.2.of_iso d.symm, h.1⟩, fun h ↦ ⟨h.2, h.1.of_iso d⟩⟩

lemma weilDual_shift (K : WeilComplex k ℓ X) (n : ℤ) :
    Nonempty (weilDual (K⟦n⟧) ≅ (weilDual K)⟦-n⟧) := by
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X ↘ Spec (.of k))
  obtain ⟨c, _⟩ := WeilComplex.exists_commShift_isTriangulated_verdierDual k ℓ X
  let D := WeilComplex.verdierDual k ℓ X
  exact ⟨D.mapIso ((shiftFunctorOpIso _ (-n) n (by omega)).symm.app (op K)) ≪≫
    (D.commShiftIso (-n)).app (op K)⟩

lemma weilPure_shift_iff (K : WeilComplex k ℓ X) (n : ℤ) :
    WeilPure ι (w + n) (K⟦n⟧) ↔ WeilPure ι w K := by
  obtain ⟨e⟩ := weilDual_shift K n
  unfold WeilPure WeilWeightGE
  refine and_congr (WeilComplex.isMixedOfWeightsAtMost_shift_iff n) ?_
  rw [show -(w + (n : ℝ)) = -w + ((-n : ℤ) : ℝ) by push_cast; ring,
    ← WeilComplex.isMixedOfWeightsAtMost_shift_iff (K := weilDual K) (-n)]
  exact ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

lemma WeilPure.proper {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    [IsSeparated (Y ↘ Spec (.of k))] (h : WeilPure ι w K) (f : X ⟶ Y)
    [f.IsOver (Spec (.of k))] [IsProper f] :
    WeilPure ι w ((WeilComplex.derivedLowerShriek k ℓ f).obj K) ∧
    WeilPure ι w ((WeilComplex.derivedLowerStar f).obj K) := by
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X ↘ Spec (.of k))
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (Y ↘ Spec (.of k))
  obtain ⟨d⟩ := WeilComplex.nonempty_verdierDual_derivedLowerShriek_iso f K
  obtain ⟨e⟩ := WeilComplex.nonempty_derivedLowerShriekIsoDerivedLowerStar f (weilDual K)
  obtain ⟨e'⟩ := WeilComplex.nonempty_derivedLowerShriekIsoDerivedLowerStar f K
  have hu := h.1.derivedLowerShriek f
  have hl := WeilComplex.IsMixedOfWeightsAtMost.derivedLowerShriek h.2 f
  have hp : WeilPure ι w ((WeilComplex.derivedLowerShriek k ℓ f).obj K) :=
    ⟨hu, hl.of_iso (e ≪≫ d.symm)⟩
  exact ⟨hp, hp.of_iso e'⟩

theorem weilWeights : WeilWeightsStatement.{u} := by
  intro k _ _ ℓ _ _ ι w X _ _ _ _ K
  exact ⟨weilPure_dual_iff K, weilPure_shift_iff K, fun Y _ _ _ _ f _ _ h ↦ h.proper f⟩

end Langlands.Geometry.Perverse
