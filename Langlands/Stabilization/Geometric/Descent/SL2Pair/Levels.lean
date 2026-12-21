import Langlands.Stabilization.Geometric.Descent.SL2Pair.Integral
import Langlands.Stabilization.Geometric.Descent.SL2Pair.Centralizer
import Langlands.Stabilization.Geometric.Descent.SL2Pair.Discriminant
import Langlands.Stabilization.Geometric.Descent.TrivialQuotient
import Langlands.Stabilization.Geometric.Descent.DescendantLevels
import Langlands.Stabilization.Geometric.Descent.CentralUnits
import Langlands.Stabilization.Geometric.Descent.ConnectedCentralizer
import Langlands.GroupScheme.CorepresentedComultiplication

/-! # Outside levels for the quarter turn and transvection -/

noncomputable section

universe u

open _root_.AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.Geometric.Descent

theorem localSection_finite {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (x : rationalPoints G) (v : FinitePlace F) :
    localSection x (.inr v) =
      GaloisPoint.extend F (FiniteCompletion F v) G (rationalCoeffEquiv F G x) := by
  change ((G.affinePointMap _).comp (G.affinePointMap _)) (rationalCoeffEquiv F G x) = _
  erw [← GroupScheme.affinePointMap_comp]
  rfl

namespace SL2Pair

section Split

variable (F : Type u) [Field F] [NumberField F]

local instance completionValuativeRel (v : FinitePlace F) : ValuativeRel (FiniteCompletion F v) :=
  FiniteCompletion.valuativeRel v

local instance completionLocalField (v : FinitePlace F) :
    IsNonarchimedeanLocalField (FiniteCompletion F v) := FiniteCompletion.isNonarchimedeanLocalField v

/-- The split integral subgroups at finite places and the whole group at infinity. -/
def splitLevels : Levels (group F)
  | .inl _ => ⊤
  | .inr v => level F (FiniteCompletion F v) 𝒪[FiniteCompletion F v]

theorem splitLevels_hyperspecial (v : FinitePlace F) :
    IsHyperspecial v (splitLevels F (.inr v)) :=
  ⟨integralModel F (FiniteCompletion F v) 𝒪[FiniteCompletion F v],
    integralModel_reductive F (FiniteCompletion F v) 𝒪[FiniteCompletion F v], rfl⟩

theorem splitLevels_compact (v : FinitePlace F) :
    IsCompact (splitLevels F (.inr v) : Set (PlaceGroupPoints F (group F) (.inr v))) := by
  let := (group_reductive F).isAffineHom
  exact (splitLevels_hyperspecial F v).maximalCompact.1

theorem c_mem_splitLevels (v : Place F) : localSection (c F) v ∈ splitLevels F v := by
  cases v with
  | inl w => exact Subgroup.mem_top _
  | inr v =>
    rw [localSection_finite]
    exact c_mem_level F (FiniteCompletion F v) 𝒪[FiniteCompletion F v]

theorem u_mem_splitLevels (v : Place F) : localSection (u F) v ∈ splitLevels F v := by
  cases v with
  | inl w => exact Subgroup.mem_top _
  | inr v =>
    rw [localSection_finite]
    exact u_mem_level F (FiniteCompletion F v) 𝒪[FiniteCompletion F v]

theorem gamma_mem_splitLevels (v : Place F) : localSection (gamma F) v ∈ splitLevels F v := by
  cases v with
  | inl w => exact Subgroup.mem_top _
  | inr v =>
    rw [localSection_finite]
    exact gamma_mem_level F (FiniteCompletion F v) 𝒪[FiniteCompletion F v]

variable (S : Finset (Place F))

theorem splitLevels_outside : HyperspecialOutside S (splitLevels F) :=
  fun v _ => splitLevels_hyperspecial F v

theorem conjugates_one : ConjugatesOutside S (splitLevels F) (c F) 1 := by
  intro v _
  rw [map_one, one_mul, inv_one, mul_one]
  exact c_mem_splitLevels F v

theorem carries_one : CarriesOutside (𝟙 (group F)) S (splitLevels F) (c F) 1 := by
  rw [CarriesOutside, TrivialQuotient.levels, map_one]
  exact conjugates_one F S

theorem bounded_c (hS : ∀ w : InfinitePlace F, Sum.inl w ∈ S) : BoundedOutside S (c F) := by
  rintro (w | v) hv
  · exact (hv (hS w)).elim
  · exact ⟨splitLevels F (.inr v), splitLevels_compact F v, c_mem_splitLevels F _⟩

end Split

section Rational

variable (hG : IsConnectedReductive (group ℚ)) (S : Finset (Place ℚ))

theorem elliptic_c (h : CentralizerStatement) : IsElliptic hG (c ℚ) := by
  obtain ⟨e, _⟩ := (h.2.2.2.2.2 hG).2.1
  apply isElliptic_of_trivial_central_cocharacters
  intro ν hν
  apply (cancel_mono e.hom).mp
  rw [Limits.zero_comp]
  exact h.2.2.2.2.1 _ (hν.comp_iso e)

theorem invariantWeight_c (h : CentralizerStatement) :
    invariantWeight hG S (splitLevels ℚ) (c ℚ) = 1 := by
  exact ite_eq_left ⟨elliptic_c hG h, 1, conjugates_one ℚ S⟩

theorem stableIndicator_c (h : CentralizerStatement) (hS : essentialPlaces ℚ ⊆ S) :
    stableIndicator hG S (c ℚ) = 1 := by
  exact ite_eq_left ⟨elliptic_c hG h, bounded_c ℚ S (fun w => hS (infinite_mem_essentialPlaces ℚ w))⟩

open Langlands.GroupScheme.AlgebraicFundamentalGroup in
theorem stableWeight_c (h : CentralizerStatement) (hS : essentialPlaces ℚ ⊆ S)
    (a : Choice ℚ (group ℚ)) (b : Choice ℚ (descendant hG (c ℚ) (𝟙 _))) :
    stableWeight hG S (c ℚ) (𝟙 _) a b =
      (tamagawaFactor a : ℂ) * (tamagawaFactor b : ℂ)⁻¹ := by
  rw [stableWeight, stableIndicator_c hG S h hS, one_mul]

theorem descendant_hyperspecial (hj : JordanStatement.{0}) (hd : DiscriminantStatement)
    (hl : DescendantLevelsStatement.{0}) (hS : essentialPlaces ℚ ⊆ S) :
    HyperspecialOutside S (descendantLevels hG (c ℚ) (𝟙 _) (splitLevels ℚ) 1) := by
  have hq := TrivialQuotient.quotient hG
  exact (hl ℚ _ _ _ _ _ hq S (splitLevels ℚ) (c ℚ) (splitLevels_outside ℚ S)
    (hj ℚ).2.2.2.2.2.1 (((hd hG).2.2 S).1.mpr hS) 1 (carries_one ℚ S)).2.2.1

/-- The rational transvection in the inverse image of the neutral centralizer. -/
def descendantShear (h : CentralizerStatement) : rationalPoints (descendant hG (c ℚ) (𝟙 _)) :=
  rationalPoints.map
    (ConnectedCentralizer.descendantIso hG (c ℚ) h.2.2.2.1 (h.2.2.2.2.2 hG).1).inv
    (modelShear ℚ)

theorem descendantι_shear (h : CentralizerStatement) :
    rationalPoints.map (descendantι hG (c ℚ) (𝟙 _)) (descendantShear hG h) = u ℚ := by
  let e := ConnectedCentralizer.descendantIso hG (c ℚ) h.2.2.2.1 (h.2.2.2.2.2 hG).1
  have he : e.inv ≫ descendantι hG (c ℚ) (𝟙 _) = modelι ℚ := by
    rw [← ConnectedCentralizer.descendantIso_hom_comp hG (c ℚ) h.2.2.2.1 (h.2.2.2.2.2 hG).1]
    exact e.inv_hom_id_assoc _
  rw [← modelι_shear, ← he]
  simp only [descendantShear, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc, e]

theorem descendantShear_mem (h : CentralizerStatement) (v : Place ℚ) :
    localSection (descendantShear hG h) v ∈
      descendantLevels hG (c ℚ) (𝟙 _) (splitLevels ℚ) 1 v := by
  rw [mem_descendantLevels, map_one, inv_one, one_mul, mul_one, ← localSection_map,
    descendantι_shear]
  exact u_mem_splitLevels ℚ v

end Rational

end SL2Pair
end Langlands.Stabilization.Geometric.Descent
