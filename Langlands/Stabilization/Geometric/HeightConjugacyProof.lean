import Langlands.Stabilization.Geometric.HeightConjugacy
import Langlands.Stabilization.Geometric.HeightInsertionProof
import Langlands.Global.AdelicPositiveDecompositionProof
import Langlands.Global.AdelicPositiveTorusCompatibility

/-! # Removing the height of a conjugator by central translation -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]

theorem ComponentLocalization.toPlacePoints_surjective {v : Place F} {C : Component F}
    {D : Component (AtPlace F v)} (l : ComponentLocalization C D) :
    Function.Surjective l.toPlacePoints := by
  let e := CommAlgCat.isoMk (AtPlace.equiv F v)
  have hs : Function.Surjective (C.G.affinePointMap e.hom) := by
    intro x
    refine ⟨C.G.affinePointMap e.inv x, ?_⟩
    rw [← MonoidHom.comp_apply, ← C.G.affinePointMap_comp, e.inv_hom_id, C.G.affinePointMap_id]
    rfl
  exact hs.comp ((GaloisPointComparison.baseChangeCoeffEquiv F (AtPlace F v) C.G).surjective.comp
    (rationalPoints.mapEquiv l.iso.symm).surjective)

namespace GlobalKGroup

variable (G : GlobalKGroup F) (S : Finset (Place F)) (i : G.Index)

theorem mem_insertComponent_range (g : AdelicGroupPoints F (G.component i).G) :
    g ∈ (G.insertComponent S i).range ↔ ∀ v ∉ S, atPlace F (G.component i).G v g = 1 := by
  let _ := (G.component i).reductive.isAffineHom
  let _ := isAffine_of_isAffineHom (G.component i).G.X.hom
  constructor
  · rintro ⟨x, rfl⟩ v hv
    exact G.atPlace_insertComponent_of_notMem S i x hv
  · intro hg
    choose x hx using fun v : S => ((G.localization v.val).component i).toPlacePoints_surjective
      (atPlace F (G.component i).G v.val g)
    refine ⟨x, ext_atPlace F (G.component i).G ?_⟩
    intro v
    by_cases hv : v ∈ S
    · exact (G.atPlace_insertComponent S i x ⟨v, hv⟩).trans (hx ⟨v, hv⟩)
    · exact (G.atPlace_insertComponent_of_notMem S i x hv).trans (hg v hv).symm

theorem exists_central_height_correction (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (g : G.ComponentPoints S (G.indices S i)) :
    ∃ c ∈ Subgroup.center (G.ComponentPoints S (G.indices S i)), G.height S i (c⁻¹ * g) = 1 := by
  let _ := (G.component i).reductive.isAffineHom
  let _ := (G.component i).reductive.smooth
  obtain ⟨T, a, ha, E, hE⟩ :=
    adelicPositiveDecompositionStatement F (G.component i).G (G.component i).reductive
  obtain ⟨⟨t, n⟩, he⟩ := E.surjective (G.insertComponent S i g)
  let z := AdelicGroupPoints.map F T.toGrp (G.component i).G a t.val
  have hz : G.insertComponent S i g = z * n.val := he.symm.trans (hE (t, n))
  have hr : z ∈ (G.insertComponent S i).range := by
    rw [G.mem_insertComponent_range]
    rintro (w | v) hv
    · exact (hv (hS w)).elim
    · have ht : atPlace F T.toGrp (.inr v) t.val = 1 :=
        atFinitePlace_intrinsic F T ha.1.1.1 v t
      dsimp only [z]
      rw [atPlace_map, ht, map_one]
  obtain ⟨c, hc⟩ := hr
  refine ⟨c, Subgroup.mem_center_iff.mpr ?_, ?_⟩
  · intro y
    apply G.insertComponent_injective S i
    rw [map_mul, map_mul, hc]
    exact (commute_of_mem_center (ha.1.2 _ t.val) (G.insertComponent S i y)).symm.eq
  · rw [← G.characterLogHom_insertComponent, MonoidHom.comp_apply, map_mul, map_inv, hc, hz,
      inv_mul_cancel_left]
    exact (characterLog_eq_zero_iff F (G.component i).G n.val).mpr n.property

end GlobalKGroup

theorem heightConjugacy : HeightConjugacyStatement.{u} := by
  intro F _ _ G S
  refine ⟨G.mem_insertComponent_range S, fun hS =>
    ⟨fun i => G.exists_central_height_correction S i hS, ?_⟩⟩
  intro Z j g
  obtain ⟨i, rfl⟩ := G.onto S j
  change G.ComponentPoints S (G.indices S i) at g
  obtain ⟨c, hc, ht⟩ := G.exists_central_height_correction S i hS g
  have hh : c⁻¹ * g ∈ Z.domain S (G.indices S i) := by
    rw [Z.domain_indices_explicit S i hS]
    change G.height S i (c⁻¹ * g) ∈ Z.heightImage i
    rw [ht]
    exact Subgroup.one_mem _
  refine ⟨⟨_, hh⟩, ?_⟩
  change MulAut.conj (c⁻¹ * g) = _
  rw [map_mul, map_inv]
  have he : MulAut.conj c = 1 := by
    apply DFunLike.ext
    intro x
    change c * x * c⁻¹ = x
    rw [← Subgroup.mem_center_iff.mp hc x, mul_inv_cancel_right]
  rw [he, inv_one, one_mul]
  rfl

end Langlands.Stabilization.Geometric
