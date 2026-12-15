import Langlands.Global.AdelicSubgroupUnimodularity
import Langlands.Global.AdelicLocalModularComparison
import Langlands.TraceFormula.AdelicFiniteSchwartzTensor
import Langlands.TraceFormula.FactorizationCuspidalTranslate

/-! # Restriction to local normal subgroups and finite approximation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory MeasureTheory.Measure Filter Topology
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme Langlands.TraceFormula
open Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj

namespace Langlands.Global

private theorem factor_mem_kernel {X Y : Type} [Group X] [Group Y]
    [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalGroup X] [T2Space X]
    (C : Subgroup X) [LocallyCompactSpace C] (D : Subgroup Y) [LocallyCompactSpace D]
    [IsTopologicalGroup Y]
    (N : Subgroup X) [N.Normal] (hN : IsClosed (N : Set X)) (e : Y ≃ₜ* N)
    (h : ∀ y, (e y).val ∈ C ↔ y ∈ D) (hm : ∀ d : D, modularCharacter d = 1)
    (d : D) : (e d.val).val ∈ (modularCharacter (G := C)).ker.map C.subtype := by
  let E : D ≃ₜ* N.subgroupOf C :=
    { toFun := fun a => ⟨⟨(e a.val).val, (h _).mpr a.property⟩, (e a.val).property⟩
      invFun := fun a => ⟨e.symm ⟨a.val.val, a.property⟩, (h _).mp (by
        rw [e.apply_symm_apply]; exact a.val.property)⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun a => Subtype.ext (Subtype.ext (congrArg (fun z : N => z.val) (e.apply_symm_apply ⟨a.val.val, a.property⟩)))
      map_mul' := fun a b => Subtype.ext (Subtype.ext (congrArg (fun z : N => z.val) (map_mul e a.val b.val)))
      continuous_toFun := (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _
        |>.subtype_mk _
      continuous_invFun := (e.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _ }
  exact ⟨(E d).val, (modularCharacter_subgroupEquiv (N.subgroupOf C)
    (hN.preimage continuous_subtype_val) E d).trans (hm d), rfl⟩

variable (k : Type) [Field k] [NumberField k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]

private def infiniteEquivKer : InfiniteAdelicGroupPoints k G ≃ₜ* (finite k G).toMonoidHom.ker where
  toFun x := ⟨ofInfinite k G x, finite_ofInfinite k G x⟩
  invFun x := infinite k G x.val
  left_inv := infinite_ofInfinite k G
  right_inv x := by
    apply Subtype.ext
    change pair k G (infinite k G x.val) 1 = x.val
    rw [← show finite k G x.val = 1 from x.property, pair_projections]
  map_mul' x y := Subtype.ext (map_mul (ofInfinite k G) x y)
  continuous_toFun := (ofInfinite k G).continuous.subtype_mk _
  continuous_invFun := (infinite k G).continuous.comp continuous_subtype_val

/-- The projections detect equality even if the infinite components stay grouped. -/
theorem AdelicGroupPoints.ext_infinite_finitePlace {x y : AdelicGroupPoints k G}
    (hi : infinite k G x = infinite k G y)
    (hf : ∀ v, atPlace k G (.inr v) x = atPlace k G (.inr v) y) : x = y := by
  apply ext_atPlace k G
  rintro (w|v)
  · change atInfinitePlace k G w x = atInfinitePlace k G w y
    rw [atInfinitePlace_eq_atPlace_infinite, atInfinitePlace_eq_atPlace_infinite, hi]
  · exact hf v

/-- The infinite insertion has trivial components at all finite places. -/
theorem AdelicGroupPoints.atPlace_inr_ofInfinite (v : FinitePlace k)
    (y : InfiniteAdelicGroupPoints k G) : atPlace k G (.inr v) (ofInfinite k G y) = 1 := by
  rw [← finiteTensorProjection_finite, finite_ofInfinite, map_one]

/-- Restrict the modular character to the individual normal factors. -/
theorem adelicSubgroupUnimodularity : AdelicSubgroupUnimodularity := by
  classical
  intro F _ _ J _ _ C R D hC hR hD hmem
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : LocallyCompactSpace R := hR.locallyCompactSpace
  let : ∀ v, LocallyCompactSpace (D v) := fun v => (hD v).locallyCompactSpace
  intro hr hd x
  let K := (modularCharacter (G := C)).ker.map C.subtype
  have hK : IsClosed (K : Set (AdelicGroupPoints F J)) := by
    exact hC.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_eq (Langlands.Haar.continuous_modularCharacter_of_locallyCompact (G := C)) continuous_const)
  have hi : ofInfinite F J (infinite F J x.val) ∈ K := by
    refine factor_mem_kernel C R (finite F J).toMonoidHom.ker
      (isClosed_eq (finite F J).continuous continuous_const) (infiniteEquivKer F J) ?_ hr
      ⟨_, ((hmem _).mp x.property).1⟩
    intro u
    change ofInfinite F J u ∈ C ↔ _
    rw [hmem, infinite_ofInfinite]
    exact and_iff_left (fun v => by rw [atPlace_inr_ofInfinite]; exact (D v).one_mem)
  have hv (v : FinitePlace F) : ofPlace F J (.inr v) (atPlace F J (.inr v) x.val) ∈ K := by
    refine factor_mem_kernel C (D v) (ofPlace F J (.inr v)).range
      (isClosedEmbedding_ofPlace F J _).isClosed_range (ofPlaceEquiv F J _) ?_ (hd v)
      ⟨_, ((hmem _).mp x.property).2 v⟩
    intro u
    change ofPlace F J (.inr v) u ∈ C ↔ _
    rw [hmem, infinite_ofPlace_finite]
    constructor
    · intro h
      simpa only [atPlace_ofPlace_same] using h.2 v
    · refine fun hu => ⟨R.one_mem, fun w => ?_⟩
      by_cases hw : w = v
      · subst w; rwa [atPlace_ofPlace_same]
      rw [atPlace_ofPlace_of_ne F J (.inr v) (.inr w) (by simpa using hw)]
      exact (D w).one_mem
  let z := x.val * (ofInfinite F J (infinite F J x.val))⁻¹
  have hz : z ∈ K := by
    let : DecidableEq (Place F) := Classical.decEq _
    apply hK.mem_of_tendsto (tendsto_truncate F J z)
    filter_upwards with s
    induction s using Finset.induction_on with
    | empty => rw [truncate_empty]; exact K.one_mem
    | @insert v s h ih =>
      rw [truncate_insert F J s z v h]
      refine K.mul_mem ?_ ih
      cases v with
      | inl w =>
        change ofPlace F J (.inl w) (atInfinitePlace F J w z) ∈ K
        rw [atInfinitePlace_eq_atPlace_infinite, show infinite F J z = 1 by
          dsimp only [z]; rw [map_mul, map_inv, infinite_ofInfinite, mul_inv_cancel],
          map_one]
        change ofPlace F J (.inl w) 1 ∈ K
        rw [map_one]
        exact K.one_mem
      | inr v =>
        dsimp only [z]
        rw [map_mul, map_inv, atPlace_inr_ofInfinite, inv_one, mul_one]
        exact hv v
  have hx : x.val ∈ K := by simpa only [z, inv_mul_cancel_right] using K.mul_mem hz hi
  obtain ⟨y, hy, he⟩ := hx
  exact (Subtype.ext he : y = x) ▸ (show modularCharacter y = 1 from hy)

end Langlands.Global
