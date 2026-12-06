import Langlands.BaseChange.HoweGermAdamsComparison
import Langlands.BaseChange.HoweGermPolynomialPairing
import Mathlib.Data.Finset.Preimage

/-! # Adams substitution for the incidence-table pairing -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear MvPolynomial

universe u

variable {σ τ ι : Type*} [Fintype ι]

private def mapColumns {sizes : ι → ℕ} (e : τ ↪ σ) (t : IncidenceColumns τ sizes) :
    IncidenceColumns σ sizes :=
  fun j => ⟨(t j).val.map e, (Finset.card_map e).trans (t j).property⟩

private theorem incidenceExponents_mapColumns {sizes : ι → ℕ} (e : τ ↪ σ)
    (t : IncidenceColumns τ sizes) :
    incidenceExponents (mapColumns e t) = (incidenceExponents t).embDomain e := by
  simp only [incidenceExponents, mapColumns, Finset.sum_map, Finsupp.embDomain_eq_mapDomain,
    Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]

private theorem mem_support_incidenceExponents {sizes : ι → ℕ} (t : IncidenceColumns σ sizes)
    {i : σ} {j : ι} (hi : i ∈ (t j).val) : i ∈ (incidenceExponents t).support := by
  classical
  apply Finsupp.mem_support_iff.mpr
  simp only [incidenceExponents, Finsupp.finsetSum_apply]
  apply ne_of_gt
  calc
    0 < Finsupp.single i (1 : ℕ) i := by simp
    _ ≤ ∑ k ∈ (t j).val, Finsupp.single k (1 : ℕ) i :=
      Finset.single_le_sum (f := fun k => Finsupp.single k (1 : ℕ) i)
        (fun _ _ => Nat.zero_le _) hi
    _ ≤ ∑ l, ∑ k ∈ (t l).val, Finsupp.single k (1 : ℕ) i :=
      Finset.single_le_sum (f := fun l => ∑ k ∈ (t l).val, Finsupp.single k (1 : ℕ) i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- Inserting zero rows along a row embedding preserves the number of tables. -/
theorem incidenceCount_embDomain [Fintype σ] [Fintype τ]
    (e : τ ↪ σ) (sizes : ι → ℕ) (rows : τ →₀ ℕ) :
    incidenceCount sizes (rows.embDomain e) = incidenceCount sizes rows := by
  classical
  symm
  unfold incidenceCount
  apply Finset.card_nbij (mapColumns e)
  · intro t ht
    have ht' : incidenceExponents t = rows := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [incidenceExponents_mapColumns, ht']⟩
  · intro t _ s _ h
    funext j
    apply Subtype.ext
    exact Finset.map_injective e (congrArg (fun c : IncidenceColumns σ sizes => (c j).val) h)
  · intro s hs
    have hs' : incidenceExponents s = rows.embDomain e := (Finset.mem_filter.mp hs).2
    have hrange (j : ι) (i : σ) (hi : i ∈ (s j).val) : i ∈ Set.range e := by
      have h := mem_support_incidenceExponents s hi
      rw [hs', Finsupp.support_embDomain] at h
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h
      exact ⟨a, rfl⟩
    have hmap (j : ι) : (((s j).val.preimage e e.injective.injOn).map e) = (s j).val := by
      ext i
      constructor
      · intro hi
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
        exact Finset.mem_preimage.mp ha
      · intro hi
        obtain ⟨a, rfl⟩ := hrange j i hi
        exact Finset.mem_map.mpr ⟨a, Finset.mem_preimage.mpr hi, rfl⟩
    let t : IncidenceColumns τ sizes := fun j =>
      ⟨(s j).val.preimage e e.injective.injOn, by
        rw [← Finset.card_map e, hmap]
        exact (s j).property⟩
    have hts : mapColumns e t = s := funext fun j => Subtype.ext (hmap j)
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hts⟩
    apply Finsupp.embDomain_injective e
    rw [← incidenceExponents_mapColumns, hts, hs']

/-- Pair the complete symmetric product of the given shape with the germ expansion. -/
def howeGermShapePairing {R : Type u} [CommSemiring R] {n : ℕ}
    (germs : n.Partition → R) (shape : BlockShape n) : R :=
  ∑ part, germs part *
    (incidenceCount (partitionColumnSizes part) (Finsupp.equivFunOnFinite.symm shape.size) : R)

private theorem embDomain_exponentBlockShape {N n : ℕ} (a : Fin N →₀ ℕ) (ha : a.degree = n) :
    (Finsupp.equivFunOnFinite.symm (exponentBlockShape a ha).size).embDomain
        (a.support.orderEmbOfFin rfl).toEmbedding = a := by
  let e := (a.support.orderEmbOfFin rfl).toEmbedding
  change (Finsupp.equivFunOnFinite.symm (fun j => a (e j))).embDomain e = a
  ext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [Finsupp.embDomain_apply_self]
    rfl
  · rw [Finsupp.embDomain_of_notMem_range _ _ i hi]
    have hrange : Set.range e = ↑a.support := Finset.range_orderEmbOfFin a.support rfl
    rw [hrange] at hi
    exact (Finsupp.notMem_support_iff.mp hi).symm

/-- The monomial coefficient is the pairing for the shape of its positive exponents. -/
theorem coeff_howeGermPolynomial_eq_shapePairing {R : Type u} [CommSemiring R] {N n : ℕ}
    (germs : n.Partition → R) (a : Fin N →₀ ℕ) (ha : a.degree = n) :
    (howeGermPolynomial germs).coeff a = howeGermShapePairing germs (exponentBlockShape a ha) := by
  rw [(howeGermPolynomialPairing (Fin N) R n germs).2]
  unfold howeGermShapePairing
  apply Finset.sum_congr rfl
  intro part _
  have h := incidenceCount_embDomain (a.support.orderEmbOfFin rfl).toEmbedding
    (partitionColumnSizes part) (Finsupp.equivFunOnFinite.symm (exponentBlockShape a ha).size)
  have hrows := congrArg (incidenceCount (partitionColumnSizes part))
    (embDomain_exponentBlockShape a ha)
  exact congrArg (fun count : ℕ => germs part * (count : R)) (hrows.symm.trans h)

/-- The recurrence on complete/elementary pairings determines the Adams substitution. -/
def HoweGermIncidenceRecurrenceStatement : Prop :=
  ∀ (R : Type u) [CommSemiring R] (N n m f : ℕ), 0 < f → f * m = n →
  ∀ (germs : n.Partition → R) (lowerGerms : m.Partition → R),
    (∀ shape : BlockShape n,
      ((¬ ∀ i, f ∣ shape.size i) → howeGermShapePairing germs shape = 0) ∧
      ((∀ i, f ∣ shape.size i) →
        ∃ lowerShape : BlockShape m, lowerShape.length = shape.length ∧
          (∀ (i : Fin lowerShape.length) (j : Fin shape.length), (i : ℕ) = j →
            f * lowerShape.size i = shape.size j) ∧
          howeGermShapePairing germs shape = howeGermShapePairing lowerGerms lowerShape)) →
    howeGermPolynomial (σ := Fin N) germs = expand f (howeGermPolynomial lowerGerms)

/-- Apply coefficient uniqueness after identifying the monomial coefficients
with the incidence pairings indexed by ordered positive exponents. -/
theorem howeGermIncidenceRecurrence : HoweGermIncidenceRecurrenceStatement.{u} := by
  intro R _ N n m f hf hnm germs lowerGerms hRec
  exact howeGermAdamsComparison R N n m f hf hnm _ _
    (howeGermPolynomialPairing (Fin N) R n germs).1
    (howeGermPolynomialPairing (Fin N) R m lowerGerms).1
    (howeGermShapePairing germs) (howeGermShapePairing lowerGerms)
    (coeff_howeGermPolynomial_eq_shapePairing germs)
    (coeff_howeGermPolynomial_eq_shapePairing lowerGerms) hRec

end Langlands.BaseChange
