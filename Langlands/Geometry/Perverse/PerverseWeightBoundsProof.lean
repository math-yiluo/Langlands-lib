import Langlands.Geometry.Perverse.PerverseWeightBounds
import Langlands.Geometry.Perverse.ArithmeticExtensionsProof
import Langlands.Geometry.Perverse.PerverseExtensionsProof
import Langlands.Geometry.Perverse.WeilWeightsProof
import Langlands.Correspondence.Laumon.WeilRealizationOperations

/-! # From extremal perverse cohomology to all weight bounds -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open CategoryTheory.Pretriangulated Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

section

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C] (t : TStructure C)
  (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂]

private lemma descendBound (back : ∀ L, P L → P (L⟦(-1 : ℤ)⟧))
    (top : ∀ (i : ℤ) (L : C), t.IsLE L i → P L → P ((t.truncGE i).obj L))
    (K : C) (hK : P K) (b : ℤ) [t.IsLE K b] (n : ℤ) : P ((t.truncLE n).obj K) := by
  by_cases h : b ≤ n
  · have := t.isLE_of_le K b n h
    exact P.prop_of_iso (asIso ((t.truncLEι n).app K)).symm hK
  have ih := descendBound back top K hK b (n + 1)
  let L := (t.truncLE (n + 1)).obj K
  have ht := top (n + 1) L inferInstance ih
  have := t.isIso_truncLE_map_truncLEι_app n (n + 1) (by omega) K
  apply P.prop_of_iso (asIso ((t.truncLE n).map ((t.truncLEι (n + 1)).app K)))
  exact P.ext_of_isTriangulatedClosed₂ _
    (inv_rot_of_distTriang _ (t.triangleLEGE_distinguished n (n + 1) rfl L)) (back _ ht) ih
termination_by (b - n).toNat
decreasing_by omega

private lemma ascendBound (forward : ∀ L, P L → P (L⟦(1 : ℤ)⟧))
    (bot : ∀ (i : ℤ) (L : C), t.IsGE L i → P L → P ((t.truncLE i).obj L))
    (K : C) (hK : P K) (a : ℤ) [t.IsGE K a] (n : ℤ) : P ((t.truncGE n).obj K) := by
  by_cases h : n ≤ a
  · have := t.isGE_of_ge K n a h
    exact P.prop_of_iso (asIso ((t.truncGEπ n).app K)) hK
  have ih := ascendBound forward bot K hK a (n - 1)
  let L := (t.truncGE (n - 1)).obj K
  have ht := bot (n - 1) L inferInstance ih
  have := t.isIso_truncGE_map_truncGEπ_app n (n - 1) (by omega) K
  apply P.prop_of_iso (asIso ((t.truncGE n).map ((t.truncGEπ (n - 1)).app K))).symm
  exact P.ext_of_isTriangulatedClosed₂ _
    (rot_of_distTriang _ (t.triangleLEGE_distinguished (n - 1) n (by omega) L)) ih (forward _ ht)
termination_by (n - a).toNat
decreasing_by omega

end

section

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C] (t : TStructure C)
  (P : ℝ → ObjectProperty C) (he : ∀ w, ExtensionStable (P w))
  (hs : ∀ (w : ℝ) (L : C) (i : ℤ), P (w + i) (L⟦i⟧) ↔ P w L)

include he hs

private lemma upperPieces (back : ∀ w L, P w L → P w (L⟦(-1 : ℤ)⟧))
    (zero : ∀ w L, t.IsLE L 0 → P w L → P w ((t.truncGE 0).obj L))
    (w : ℝ) (K : C) (hb : t.bounded K) (hK : P w K) (i : ℤ) :
    P w ((t.truncGELE i i).obj K) := by
  have top (n : ℤ) (L : C) (h : t.IsLE L n) (hl : P w L) : P w ((t.truncGE n).obj L) := by
    have := (he (w + n)).2.1
    apply (hs w _ n).mp
    exact (P (w + n)).prop_of_iso (shiftTruncGEIso t L n n 0 (by omega)).symm
      (zero _ _ (t.isLE_shift L n n 0 (by omega)) ((hs w L n).mpr hl))
  obtain ⟨_, b, hb⟩ := hb
  obtain ⟨_, _, _⟩ := he w
  exact top i _ inferInstance (descendBound t (P w) (back w) top K hK b i)

private lemma lowerPieces (forward : ∀ w L, P w L → P w (L⟦(1 : ℤ)⟧))
    (zero : ∀ w L, t.IsGE L 0 → P w L → P w ((t.truncLE 0).obj L))
    (w : ℝ) (K : C) (hb : t.bounded K) (hK : P w K) (i : ℤ) :
    P w ((t.truncGELE i i).obj K) := by
  have bot (n : ℤ) (L : C) (h : t.IsGE L n) (hl : P w L) : P w ((t.truncLE n).obj L) := by
    have := (he (w + n)).2.1
    apply (hs w _ n).mp
    exact (P (w + n)).prop_of_iso (shiftTruncLEIso t L n n 0 (by omega)).symm
      (zero _ _ (t.isGE_shift L n n 0 (by omega)) ((hs w L n).mpr hl))
  obtain ⟨⟨a, ha⟩, _⟩ := hb
  obtain ⟨_, _, _⟩ := he w
  apply (P w).prop_of_iso ((t.truncGELEIsoLEGE i i).app K).symm
  exact bot i _ inferInstance (ascendBound t (P w) (forward w) bot K hK a i)

end

attribute [local instance 30000] adicDerived

private lemma criterionOfPieces (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})
    [TopologicalSpace.NoetherianSpace X] (h : HasMiddleCut ℓ X 0)
    (hb : ∀ K : Db ℓ X, (middleTStructure ℓ X h).bounded K)
    (P : ℝ → ObjectProperty (Db ℓ X)) (he : ∀ w, ExtensionStable (P w))
    (hs : ∀ (w : ℝ) (L : Db ℓ X) (i : ℤ), P (w + i) (L⟦i⟧) ↔ P w L)
    (hp : ∀ w K, (middleTStructure ℓ X h).bounded K → P w K →
      ∀ i : ℤ, P w (((middleTStructure ℓ X h).truncGELE i i).obj K)) :
    PerverseWeightCriterion ℓ X h P := by
  let t := middleTStructure ℓ X h
  intro w K
  obtain ⟨_, _, _⟩ := he w
  have factors (i : ℤ) : P w ((t.truncGELE i i).obj K) ↔
      P (w + i) ((perverseCohomology ℓ X h i).obj K).obj := by
    have hi := hs (w + i) ((perverseCohomology ℓ X h i).obj K).obj (-i)
    rw [Int.cast_neg, add_neg_cancel_right] at hi
    exact Iff.trans ⟨(P w).prop_of_iso (gradedPieceIso t K i),
      (P w).prop_of_iso (gradedPieceIso t K i).symm⟩ hi
  refine ⟨⟨fun hk i ↦ (factors i).mp (hp w K (hb K) hk i), fun hg ↦ ?_⟩, fun hk ↦ ?_⟩
  · exact (of_graded_factors t K (P w) (fun i ↦ (factors i).mpr (hg i)) (hb K)).1
  · exact (of_graded_factors t K (P w) (hp w K (hb K) hk) (hb K)).2

section

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (ι : PadicAlgCl ℓ →+* ℂ)

local instance : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
local instance : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
local instance : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›

lemma arithmeticWeightLE_shift_iff (w : ℝ) (K : Db ℓ X.left) (n : ℤ) :
    ArithmeticWeightLE ι (w + n) X (K⟦n⟧) ↔ ArithmeticWeightLE ι w X K := by
  let e := (weilRealizationShiftIso ℓ X n).app K
  unfold ArithmeticWeightLE
  rw [← WeilComplex.isMixedOfWeightsAtMost_shift_iff (w := w)
    (K := (weilRealization k ℓ X).obj K) n]
  exact ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

lemma arithmeticWeightGE_shift_iff (w : ℝ) (K : Db ℓ X.left) (n : ℤ) :
    ArithmeticWeightGE ι (w + n) X (K⟦n⟧) ↔ ArithmeticWeightGE ι w X K := by
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ)
    (X.left ↘ Spec (.of k))
  let e := (weilRealizationShiftIso ℓ X n).app K
  obtain ⟨d⟩ := weilDual_shift ((weilRealization k ℓ X).obj K) n
  let f := (WeilComplex.verdierDual k ℓ X.left).mapIso e.symm.op ≪≫ d
  unfold ArithmeticWeightGE WeilWeightGE
  rw [show -(w + (n : ℝ)) = -w + ((-n : ℤ) : ℝ) by push_cast; ring,
    ← WeilComplex.isMixedOfWeightsAtMost_shift_iff (w := -w)
      (K := weilDual ((weilRealization k ℓ X).obj K)) (-n)]
  exact ⟨fun h ↦ h.of_iso f, fun h ↦ h.of_iso f.symm⟩

lemma arithmeticWeightLE_back (w : ℝ) (K : Db ℓ X.left) (h : ArithmeticWeightLE ι w X K) :
    ArithmeticWeightLE ι w X (K⟦(-1 : ℤ)⟧) := by
  have h' := (arithmeticWeightLE_shift_iff X ι w K (-1)).mpr h
  exact WeilComplex.IsMixedOfWeightsAtMost.mono_weight h' (by simp)

lemma arithmeticWeightGE_forward (w : ℝ) (K : Db ℓ X.left) (h : ArithmeticWeightGE ι w X K) :
    ArithmeticWeightGE ι w X (K⟦(1 : ℤ)⟧) := by
  have h' := (arithmeticWeightGE_shift_iff X ι w K 1).mpr h
  exact WeilComplex.IsMixedOfWeightsAtMost.mono_weight h' (by simp)

end

theorem perverseWeightBounds : PerverseWeightBoundsStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _
  let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  let t := middleTStructure ℓ X.left h
  obtain ⟨_, _, hb, _⟩ := middleAmplitude k (.inl inferInstance) ℓ Fact.out X.left X.hom
  intro _ _ ι
  refine ⟨⟨fun hz ↦ ?_, fun hc w K _ hk ↦ ((hc w K).2 hk 0).2⟩,
    ⟨fun hz ↦ ?_, fun hc w K _ hk ↦ ((hc w K).2 hk 0).1⟩⟩
  · let P : ℝ → ObjectProperty (Db ℓ X.left) := fun w ↦ ArithmeticWeightLE ι w X
    have he : ∀ w, ExtensionStable (P w) := fun w ↦ ((arithmeticExtensions k ℓ X).2 ι w).1
    have hs := arithmeticWeightLE_shift_iff X ι
    exact criterionOfPieces ℓ X.left h hb P he hs
      (upperPieces t P he hs (arithmeticWeightLE_back X ι) hz)
  · let P : ℝ → ObjectProperty (Db ℓ X.left) := fun w ↦ ArithmeticWeightGE ι w X
    have he : ∀ w, ExtensionStable (P w) := fun w ↦ ((arithmeticExtensions k ℓ X).2 ι w).2.1
    have hs := arithmeticWeightGE_shift_iff X ι
    exact criterionOfPieces ℓ X.left h hb P he hs
      (lowerPieces t P he hs (arithmeticWeightGE_forward X ι) hz)

end Langlands.Geometry.Perverse
