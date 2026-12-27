import Langlands.Stabilization.Geometric.LeviRowCuts
import Langlands.Stabilization.Geometric.StableOrbitalTests
import Langlands.GroupScheme.BaseChangeReflection

/-! # Height compatibility of stable orbital rows at finite places -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u w t

namespace Langlands.Stabilization.Geometric
attribute [local instance] Component.pointTopology

section
variable {k : Type u} [Field k] [CharZero k] {C : MultipleGroup k} {j : C.Index}
    {x y : (C.component j).points}

/-- A rational character takes the same value on two geometrically
conjugate points of a component. -/
theorem MultipleGroup.GeometricallyConjugate.character
    (h : C.GeometricallyConjugate (i := j) (j := j) x y)
    (χ : rationalCharacters (C.component j).G) :
    rationalCharacterEval χ x = rationalCharacterEval χ y := by
  let a : barSpec k ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk (barSpec k).hom
  have hfpqc := fieldExtension_fpqc k (AlgebraicClosure k)
  have : Surjective (algebraBaseMap k (AlgebraicClosure k)) := hfpqc.1
  have : Flat (algebraBaseMap k (AlgebraicClosure k)) := hfpqc.2.1
  have : Epi a.left := Flat.epi_of_flat_of_surjective (algebraBaseMap k (AlgebraicClosure k))
  have : Epi a := Over.epi_of_epi_left _
  obtain ⟨f, hf, _⟩ := C.isClass
  have hs : (f.ψ j j).toFun (𝟙 _) (a ≫ y) = a ≫ y :=
    ((f.ψ j j).toFun (𝟙 _)).injective (f.comp j j j (𝟙 _) (a ≫ y)).symm
  have hc : IsConj (a ≫ x) (a ≫ y) := hs ▸ h f hf
  obtain ⟨g, hg⟩ := isConj_iff.mp hc
  have he := congrArg (characterEval χ (barSpec k)) hg
  rw [map_mul, map_mul, map_inv, mul_comm _ (characterEval χ _ (a ≫ x)),
    mul_inv_cancel_right] at he
  rw [rationalCharacterEval_apply, rationalCharacterEval_apply]
  apply congrArg
  apply (cancel_epi a).mp
  rw [characterEval_apply, characterEval_apply, Category.assoc, Category.assoc] at he
  exact (Gm.pointsEquiv _ _).injective he

theorem MultipleGroup.GeometricallyConjugate.height_eq
    [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (h : C.GeometricallyConjugate (i := j) (j := j) x y) :
    (C.component j).padicChart.height x = (C.component j).padicChart.height y := by
  rw [Component.padicChart_height, Component.padicChart_height]
  unfold padicHeight
  apply AddMonoidHom.ext
  intro χ
  apply Real.exp_injective
  rw [exp_localHeight, exp_localHeight, h.character]

end

variable {F : Type u} [Field F] [NumberField F] (M : GlobalKGroup F) (v : FinitePlace F)

/-- The full localization of components is onto while the infinite
coordinates already determine a component. -/
theorem GlobalKGroup.finite_index_subsingleton :
    Subsingleton (M.localGroup (.inr v)).Index := by
  let V : Finset (Place F) := Finset.univ.image Sum.inl
  have hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V :=
    fun w => Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
  obtain ⟨i⟩ := M.nonempty
  let a := fun w : Place F => (M.localization w).index i
  have all (b : (M.localGroup (.inr v)).Index) : a (.inr v) = b := by
    obtain ⟨j, hj⟩ := M.components.surjective (Function.update a (.inr v) b)
    have he : j = i := by
      apply M.oneToOne V hV
      funext w
      have hn : w.val ≠ Sum.inr v := by
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp w.property
        rw [← hu]
        exact Sum.inl_ne_inr
      exact (congrFun hj w.val).trans (Function.update_of_ne hn _ _)
    subst j
    exact (congrFun hj (.inr v)).trans (Function.update_self _ _ _)
  exact ⟨fun b c => (all b).symm.trans (all c)⟩

namespace LeviMeasuredPlaces

open LocalLeviTests GeometricTests

variable {M} {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {K : ArchCompact W V} (D : LeviMeasuredPlaces.{u,w} ζ K)
    {I : V → Type t} (d : ∀ i, I i → (D.places.tests i).Index →₀ ℂ)

/-- Two arguments of a row are geometrically conjugate modulo the
local central torus, as in the local condition of `StableRelated`. -/
def StableSupport (i : V) : Prop :=
  ∀ δ a, a ∈ (d i δ).support → ∀ b, b ∈ (d i δ).support →
    ∃ z : W.LocalPoints i.val, (M.localGroup i.val).toMultipleGroup.GeometricallyConjugate
      (i := (D.argument i b).j) (j := (D.argument i a).j) (D.argument i b).y
      (rationalPoints.map ((W.localTorus i.val).embed (D.argument i a).j) z *
        (D.argument i a).y)

private local instance : ValuativeRel (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).localField

variable (hv : Sum.inr v ∈ V)

theorem stable_respectsHeights (h : D.StableSupport d ⟨.inr v, hv⟩) :
    respectsHeights D.unitary v (D.places.chart v hv) (D.frame ⟨.inr v, hv⟩)
      (d ⟨.inr v, hv⟩) := by
  apply respectsHeights_of_translate
  rintro δ ⟨j,k⟩ hk ⟨j',l⟩ hl
  obtain rfl : j = j' := (M.finite_index_subsingleton v).elim j j'
  obtain ⟨z, hz⟩ := h δ ⟨j,k⟩ hk ⟨j,l⟩ hl
  refine ⟨j, k, l, identify W (.inr v) j z, rfl, rfl, ?_⟩
  let C := ((M.localGroup (.inr v)).component j).padicChart
  have he : C.height (D.finite v hv j l).y =
      C.height ((identify W (.inr v) j z).val * (D.finite v hv j k).y) :=
    MultipleGroup.GeometricallyConjugate.height_eq
      (C := (M.localGroup (.inr v)).toMultipleGroup) (j := j)
      (x := (D.finite v hv j l).y)
      (y := (identify W (.inr v) j z).val * (D.finite v hv j k).y) hz
  rw [HeightChart.height_mul, add_comm] at he
  exact he

theorem rowCompact_iff (h : D.StableSupport d ⟨.inr v, hv⟩)
    (x : (D.localRows d ⟨.inr v, hv⟩).Q) :
    D.rowCompact d ⟨.inr v, hv⟩ x ↔
      ∃ S : ∀ j, Set (Heights M v j), (∀ j, (S j).Finite) ∧
        InsideRows (D.places.tests ⟨.inr v, hv⟩) (d ⟨.inr v, hv⟩)
          (inHeights D.unitary v (D.places.chart v hv) (D.frame ⟨.inr v, hv⟩) S) x :=
  finite_rows_iff D.unitary v (D.places.chart v hv) (D.frame ⟨.inr v, hv⟩)
    (d ⟨.inr v, hv⟩) (D.stable_respectsHeights v d hv h) x

theorem rowProjected_iff {G : GlobalKGroup F} (m : GlobalLeviEmbedding M G)
    (h : D.StableSupport d ⟨.inr v, hv⟩) (x : (D.localRows d ⟨.inr v, hv⟩).Q) :
    D.rowProjected m d ⟨.inr v, hv⟩ x ↔
      ∃ S : ∀ j, Set (Heights G v ((m.localLevi (.inr v)).index j)), (∀ j, IsCompact (S j)) ∧
        InsideRows (D.places.tests ⟨.inr v, hv⟩) (d ⟨.inr v, hv⟩)
          (inHeights D.unitary v (D.places.chart v hv) (D.frame ⟨.inr v, hv⟩)
            (fun j => ambientHeight ((m.localLevi (.inr v)).map j) ⁻¹' S j)) x :=
  projected_rows_iff D.unitary v (D.places.chart v hv) (D.frame ⟨.inr v, hv⟩)
    (d ⟨.inr v, hv⟩) (D.stable_respectsHeights v d hv h) x m

end LeviMeasuredPlaces
end Langlands.Stabilization.Geometric
