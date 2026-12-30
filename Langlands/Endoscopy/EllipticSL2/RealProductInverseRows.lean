import Langlands.Endoscopy.EllipticSL2.RealProductTransferDetection

/-! # The inverse pairs invisible to real transfer without finite places -/

noncomputable section
open scoped QuadraticAlgebra
open Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I J H H' : Type*} (r : I ↪ RealPlace K)
  {d : K} {W : Set (Coordinates (∅ : Finset (FinitePlace K)))}

/-- Invert a rational regular point when there is no finite coordinate restriction. -/
def inverseRow (v : Row d W) : Row d W := by
  refine ⟨v.val⁻¹, ?_, ?_⟩
  · rw [torus_inv_val]
    simpa using v.property.1
  · have he : atFinite ∅ v.val⁻¹ = atFinite ∅ v.val := Subsingleton.elim _ _
    rw [he]
    exact v.property.2

theorem inverseRow_involutive : Function.Involutive (inverseRow (d := d) (W := W)) :=
  fun v => Subtype.ext (inv_inv v.val)

theorem inverseRow_ne (v : Row d W) : inverseRow v ≠ v := by
  intro h
  have he : (v.val⁻¹).val.val = v.val.val := congrArg (fun w : Row d W => w.val.val.val) h
  have hi := congrArg QuadraticAlgebra.im he
  rw [torus_inv_val] at hi
  simp only [QuadraticAlgebra.im_star] at hi
  exact v.property.1 (by linear_combination -hi / 2)

theorem traceRow_inverse (v : Row d W) : traceRow r (inverseRow v) = traceRow r v := by
  refine Prod.ext (Subtype.ext (Subsingleton.elim _ _)) ?_
  funext i
  change embedding r i (v.val⁻¹).val.val.re = embedding r i v.val.val.val.re
  rw [torus_inv_val]
  simp

variable [Nonempty I] [Fact (¬ IsSquare d)]

theorem traceRow_eq_iff_inverse (u v : Row d W) :
    traceRow r u = traceRow r v ↔ u = v ∨ u = inverseRow v := by
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty I›
    have he : embedding r i u.val.val.val.re = embedding r i v.val.val.val.re :=
      congrFun (congrArg Prod.snd h) i
    have ht : torusTrace u.val = torusTrace v.val := by
      rw [torusTrace, torusTrace, trace_embed, trace_embed, (embedding r i).injective he]
    exact ((torusTrace_eq_iff u.val v.val).mp ht).imp Subtype.ext (fun h => Subtype.ext h)
  · rintro (rfl | rfl)
    · rfl
    · exact traceRow_inverse r v

theorem traceRow_mass (b : Row d W →₀ ℂ) (v : Row d W) :
    b.mapDomain (traceRow r) (traceRow r v) = b v + b (inverseRow v) := by
  classical
  rw [Finsupp.mapDomain_apply_eq_sum]
  have he (u : Row d W) : traceRow r u = traceRow r v ↔ u ∈ ({v, inverseRow v} : Finset _) := by
    rw [traceRow_eq_iff_inverse, Finset.mem_insert, Finset.mem_singleton]
  calc
    _ = ∑ u ∈ ({v, inverseRow v} : Finset _), b u := by
      apply Finset.sum_subset
      · intro u hu
        exact (he u).mp (Finset.mem_filter.mp hu).2
      · intro u hu hn
        exact Finsupp.notMem_support_iff.mp fun hb => hn (Finset.mem_filter.mpr ⟨hb, (he u).mpr hu⟩)
    _ = _ := by rw [Finset.sum_pair (inverseRow_ne v).symm]

theorem traceRow_mapDomain_iff (b b' : Row d W →₀ ℂ) :
    b.mapDomain (traceRow r) = b'.mapDomain (traceRow r) ↔
      ∀ v, b v + b (inverseRow v) = b' v + b' (inverseRow v) := by
  constructor
  · intro h v
    rw [← traceRow_mass r, ← traceRow_mass r, h]
  · intro h
    ext x
    by_cases hx : x ∈ Set.range (traceRow r (d := d) (W := W))
    · obtain ⟨v,rfl⟩ := hx
      rw [traceRow_mass, traceRow_mass, h]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hx, Finsupp.mapDomain_of_notMem_range _ _ hx]

variable [Fintype I] [∀ i, Fact (¬ IsSquare (radicands r d i))]
  [Fintype J] [DecidableEq J] [Fintype H]
  (hW : IsOpen W) {z : J → Points (radicands r d)}
  (hz : ∀ j i, (z j i).val.val.im = 0) (hinj : Function.Injective z)
  (π : H → J) (c : H → LocalRow d W →₀ ℂ)

include hW hz hinj in
theorem agreeOnImage_iff_inverse [Fintype H'] (b : Row d W →₀ ℂ)
    (π' : H' → J) (c' : H' → LocalRow d W →₀ ℂ) (b' : Row d W →₀ ℂ) :
    AgreeOnImage r d W (torusExpansion r c b (z := z) π) (torusExpansion r c' b' (z := z) π') ↔
      (∀ v, b v + b (inverseRow v) = b' v + b' (inverseRow v)) ∧ gather π 1 c = gather π' 1 c' := by
  rw [agreeOnImage_iff r hW hz hinj, traceRow_mapDomain_iff]

include hW hz hinj in
theorem inverseRow_indistinguishable (v : Row d W) :
    AgreeOnImage r d W (torusExpansion r c (Finsupp.single v 1) (z := z) π)
      (torusExpansion r c (Finsupp.single (inverseRow v) 1) (z := z) π) ∧
    torusExpansion r c (Finsupp.single v 1) (z := z) π ≠
      torusExpansion r c (Finsupp.single (inverseRow v) 1) (z := z) π := by
  rw [agreeOnImage_iff r hW hz hinj, ne_eq, torusExpansion_eq_iff r hW hz hinj,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, traceRow_inverse]
  refine ⟨⟨rfl, rfl⟩, fun h => ?_⟩
  have he := DFunLike.congr_fun h.1 v
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (inverseRow_ne v).symm] at he
  exact one_ne_zero he

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
