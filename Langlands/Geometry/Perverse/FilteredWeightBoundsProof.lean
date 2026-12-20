import Langlands.Geometry.Perverse.FilteredWeightBounds
import Langlands.Geometry.Perverse.FilteredWeightTestProof
import Langlands.Geometry.Perverse.PerverseWeightBoundsProof

/-! # Weight bounds detected on filtered perverse cohomology -/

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

private lemma descendFiltered (back : ∀ L, P L → P (L⟦(-1 : ℤ)⟧))
    (K : C) (top : ∀ i : ℤ, P ((t.truncLE i).obj K) → P ((t.truncGELE i i).obj K))
    (hK : P K) (b : ℤ) [t.IsLE K b] (n : ℤ) : P ((t.truncLE n).obj K) := by
  by_cases h : b ≤ n
  · have := t.isLE_of_le K b n h
    exact P.prop_of_iso (asIso ((t.truncLEι n).app K)).symm hK
  have ih := descendFiltered back K top hK b (n + 1)
  let L := (t.truncLE (n + 1)).obj K
  have ht := top (n + 1) ih
  have := t.isIso_truncLE_map_truncLEι_app n (n + 1) (by omega) K
  apply P.prop_of_iso (asIso ((t.truncLE n).map ((t.truncLEι (n + 1)).app K)))
  exact P.ext_of_isTriangulatedClosed₂ _
    (inv_rot_of_distTriang _ (t.triangleLEGE_distinguished n (n + 1) rfl L)) (back _ ht) ih
termination_by (b - n).toNat
decreasing_by omega

private lemma ascendFiltered (forward : ∀ L, P L → P (L⟦(1 : ℤ)⟧))
    (K : C) (bot : ∀ i : ℤ, P ((t.truncGE i).obj K) → P ((t.truncGELE i i).obj K))
    (hK : P K) (a : ℤ) [t.IsGE K a] (n : ℤ) : P ((t.truncGE n).obj K) := by
  by_cases h : n ≤ a
  · have := t.isGE_of_ge K n a h
    exact P.prop_of_iso (asIso ((t.truncGEπ n).app K)) hK
  have ih := ascendFiltered forward K bot hK a (n - 1)
  let L := (t.truncGE (n - 1)).obj K
  have ht := P.prop_of_iso ((t.truncGELEIsoLEGE (n - 1) (n - 1)).app K) (bot (n - 1) ih)
  have := t.isIso_truncGE_map_truncGEπ_app n (n - 1) (by omega) K
  apply P.prop_of_iso (asIso ((t.truncGE n).map ((t.truncGEπ (n - 1)).app K))).symm
  exact P.ext_of_isTriangulatedClosed₂ _
    (rot_of_distTriang _ (t.triangleLEGE_distinguished (n - 1) n (by omega) L)) ih (forward _ ht)
termination_by (n - a).toNat
decreasing_by omega

end

attribute [local instance 30000] adicDerived

private lemma boundOnFactor (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})
    [TopologicalSpace.NoetherianSpace X] (h : HasMiddleCut ℓ X 0)
    (P : ℝ → ObjectProperty (Db ℓ X)) (w : ℝ) (he : ExtensionStable (P w))
    (hs : ∀ (w : ℝ) (L : Db ℓ X) (i : ℤ), P (w + i) (L⟦i⟧) ↔ P w L)
    (K : Db ℓ X) (i : ℤ) :
    P w (((middleTStructure ℓ X h).truncGELE i i).obj K) ↔
      P (w + i) ((perverseCohomology ℓ X h i).obj K).obj := by
  have := he.2.1
  have hi := hs (w + i) ((perverseCohomology ℓ X h i).obj K).obj (-i)
  rw [Int.cast_neg, add_neg_cancel_right] at hi
  let e := gradedPieceIso (middleTStructure ℓ X h) K i
  exact Iff.trans ⟨(P w).prop_of_iso e, (P w).prop_of_iso e.symm⟩ hi

theorem filteredWeightBounds : FilteredWeightBoundsStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ h t ι K hK w
  let H := fun i ↦ ((perverseCohomology ℓ X.left h i).obj K).obj
  let U : ℝ → ObjectProperty (Db ℓ X.left) := fun v ↦ ArithmeticWeightLE ι v X
  let V : ℝ → ObjectProperty (Db ℓ X.left) := fun v ↦ ArithmeticWeightGE ι v X
  obtain ⟨_, _, hb, _⟩ := middleAmplitude k (.inl inferInstance) ℓ Fact.out X.left X.hom
  obtain ⟨⟨a, ha⟩, ⟨b, hb'⟩⟩ := hb K
  have hu : ExtensionStable (U w) := ((arithmeticExtensions k ℓ X).2 ι w).1
  have hv : ExtensionStable (V w) := ((arithmeticExtensions k ℓ X).2 ι w).2.1
  have eu := boundOnFactor ℓ X.left h U w hu (arithmeticWeightLE_shift_iff X ι) K
  have ev := boundOnFactor ℓ X.left h V w hv (arithmeticWeightGE_shift_iff X ι) K
  have top (i : ℤ) (hl : U w ((t.truncLE i).obj K)) : U w ((t.truncGELE i i).obj K) := by
    let L := ((t.truncLE i).obj K)⟦i⟧
    have hL : t.IsLE L 0 := t.isLE_shift _ i i 0 (by omega)
    have hw : U (w + i) L := (arithmeticWeightLE_shift_iff X ι w _ i).mpr hl
    have e : (t.truncGE 0).obj L ≅ H i :=
      (t.truncGE 0).mapIso (shiftTruncLEIso t K i i 0 (by omega))
    apply (eu i).mpr
    apply (filteredWeightTest k ℓ X ι 0 (H i) (hK i) (w + i)).1.mpr
    intro v hwv M hM hm f
    apply (cancel_epi e.hom).mp
    rw [comp_zero]
    exact ((perverseOrthogonality k ℓ X 0 L M hL hM).2 ι (w + i) v hw hm hwv).2.1 _
  have bot (i : ℤ) (hl : V w ((t.truncGE i).obj K)) : V w ((t.truncGELE i i).obj K) := by
    let L := ((t.truncGE i).obj K)⟦i⟧
    have hL : t.IsGE L 0 := t.isGE_shift _ i i 0 (by omega)
    have hw : V (w + i) L := (arithmeticWeightGE_shift_iff X ι w _ i).mpr hl
    have e : (t.truncLE 0).obj L ≅ H i :=
      (t.truncLE 0).mapIso (shiftTruncGEIso t K i i 0 (by omega)) ≪≫
        ((t.truncGELEIsoLEGE 0 0).app (K⟦i⟧)).symm
    apply (ev i).mpr
    apply (filteredWeightTest k ℓ X ι 0 (H i) (hK i) (w + i)).2.mpr
    intro v hvw M hM hm f
    apply (cancel_mono e.inv).mp
    rw [zero_comp]
    exact ((perverseOrthogonality k ℓ X 0 M L hM hL).2 ι v (w + i) hm hw hvw).2.2.1 _
  obtain ⟨_, _, _⟩ := hu
  obtain ⟨_, _, _⟩ := hv
  have fromU (hg : ∀ i : ℤ, U (w + i) (H i)) :=
    of_graded_factors t K (U w) (fun i ↦ (eu i).mpr (hg i)) (hb K)
  have fromV (hg : ∀ i : ℤ, V (w + i) (H i)) :=
    of_graded_factors t K (V w) (fun i ↦ (ev i).mpr (hg i)) (hb K)
  have toU (hk : U w K) (i : ℤ) : U (w + i) (H i) := (eu i).mp
    (top i (descendFiltered t (U w) (arithmeticWeightLE_back X ι w) K top hk b i))
  have toV (hk : V w K) (i : ℤ) : V (w + i) (H i) := (ev i).mp
    (bot i (ascendFiltered t (V w) (arithmeticWeightGE_forward X ι w) K bot hk a i))
  exact ⟨⟨toU, fun hg ↦ (fromU hg).1⟩, ⟨toV, fun hg ↦ (fromV hg).1⟩,
    ⟨fun hp i ↦ ⟨toU hp.1 i, toV hp.2 i⟩,
     fun hg ↦ ⟨(fromU (fun i ↦ (hg i).1)).1, (fromV (fun i ↦ (hg i).2)).1⟩⟩,
    fun hk ↦ (fromU (toU hk)).2, fun hk ↦ (fromV (toV hk)).2⟩

end Langlands.Geometry.Perverse
