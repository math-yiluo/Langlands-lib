import Langlands.Algebra.HarishChandra.HighestWeightVerma

/-! # The PBW basis of a highest-weight Verma module -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- A Lie algebra generator acts on the mirror Verma quotient by negative right
multiplication. -/
theorem highestWeightVermaAction_ι_mk (H : LieSubalgebra ℂ L) (X : H)
    (ν : H →ₗ[ℂ] ℂ) (x : L) (a : U) :
    highestWeightVermaAction H X ν (ι x) ((vermaIdeal H X (-ν)).mkQ a) =
      (vermaIdeal H X (-ν)).mkQ (a * (-ι x)) := by
  change (vermaIdeal H X (-ν)).mkQ
    (a * (UniversalEnvelopingAlgebra.lift ℂ _ (ι x) : Uᵐᵒᵖ).unop) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

namespace SortedWeightBasis

open Langlands.Algebra.UniversalEnveloping

variable {H : LieSubalgebra ℂ L} {X : H} (B : SortedWeightBasis H X)

/-- The exponents of PBW monomials with letters of negative real weight. -/
abbrev NegativeExponents := {e : Fin B.n → ℕ // ∀ i, e i ≠ 0 → realWeight B.w X i < 0}

private theorem vermaProjection_mem_negativeSpan (ν : H →ₗ[ℂ] ℂ) (a : U) :
    vermaProjection B.b B.w X (B.param (-ν)) a ∈ realNegativeLetterSpan B.b B.w X := by
  classical
  rw [← (orderedPBWBasisOf B.b).linearCombination_repr a, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun e _ => ?_
  rw [map_smul, orderedPBWBasisOf_apply, vermaProjection_monomial, vermaProjectionValue]
  split_ifs with h
  · simp
  · refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    refine ⟨fun i => if realWeight B.w X i < 0 then e i else 0, ?_, orderedPBWBasisOf_apply _ _⟩
    intro i hi
    by_contra hn
    exact hi (ite_eq_right hn)

/-- The span of the PBW monomials in negative letters identifies linearly with the
highest-weight Verma quotient. The equivalence is induced by the quotient map. -/
def negativeSpanEquivVerma (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ) :
    realNegativeLetterSpan B.b B.w X ≃ₗ[ℂ] U ⧸ vermaIdeal H X (-ν) := by
  let J := vermaIdeal H X (-ν)
  let N := realNegativeLetterSpan B.b B.w X
  let P := vermaProjection B.b B.w X (B.param (-ν))
  refine LinearEquiv.ofBijective (J.mkQ.comp N.subtype) ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have hi : (a : U) ∈ J := (Submodule.Quotient.mk_eq_zero J).mp ha
    change (a : U) ∈ vermaIdeal H X (-ν) at hi
    rw [← B.basisVermaIdeal_eq hab] at hi
    apply Subtype.ext
    change (a : U) = 0
    rw [← vermaProjection_of_mem_realNegativeLetterSpan B.b B.w X (B.param (-ν)) a.2]
    exact vermaProjection_eq_zero_of_mem_basisVermaIdeal B.b B.w B.lie_eq X
      (B.param (-ν)) B.zero B.antitone hi
  · intro v
    obtain ⟨a, rfl⟩ := J.mkQ_surjective v
    refine ⟨⟨P a, B.vermaProjection_mem_negativeSpan ν a⟩, ?_⟩
    have hi : a - P a ∈ J := by
      change a - P a ∈ vermaIdeal H X (-ν)
      rw [← B.basisVermaIdeal_eq hab]
      exact sub_vermaProjection_mem B.b B.w B.lie_eq X (B.param (-ν)) B.zero B.antitone a
    change J.mkQ (P a) = J.mkQ a
    exact (sub_eq_zero.mp (by rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero J).mpr hi)).symm

@[simp]
theorem negativeSpanEquivVerma_apply (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ)
    (a : realNegativeLetterSpan B.b B.w X) :
    B.negativeSpanEquivVerma hab ν a = (vermaIdeal H X (-ν)).mkQ (a : U) := rfl

private theorem negativeExponents_span :
    Submodule.span ℂ (Set.range (fun e : B.NegativeExponents => orderedPBWBasisOf B.b e.1)) =
      realNegativeLetterSpan B.b B.w X := by
  unfold realNegativeLetterSpan
  congr 1
  ext a
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩

/-- The basis of the Verma quotient consisting of the classes of ordered PBW
monomials in negative letters. -/
def highestWeightVermaBasis (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ) :
    Module.Basis B.NegativeExponents ℂ (U ⧸ vermaIdeal H X (-ν)) :=
  let hli := (orderedPBWBasisOf B.b).linearIndependent.comp
    (fun e : B.NegativeExponents => e.1) Subtype.val_injective
  (Module.Basis.span hli).map
    ((LinearEquiv.ofEq _ _ B.negativeExponents_span).trans (B.negativeSpanEquivVerma hab ν))

@[simp]
theorem highestWeightVermaBasis_apply (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ)
    (e : B.NegativeExponents) :
    B.highestWeightVermaBasis hab ν e = (vermaIdeal H X (-ν)).mkQ (orderedPBWMonomial B.b e.1) := by
  rw [highestWeightVermaBasis, Module.Basis.map_apply, LinearEquiv.trans_apply,
    negativeSpanEquivVerma_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.coe_span_apply,
    Function.comp_apply,
    orderedPBWBasisOf_apply]

/-- Each PBW basis vector has weight given by the highest weight plus the sum of
its letters' weights, counted with their multiplicities. -/
theorem highestWeightVermaBasis_weight (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ)
    (h : H) (e : B.NegativeExponents) :
    highestWeightVermaAction H X ν (ι (h : L)) (B.highestWeightVermaBasis hab ν e) =
      (ν h + monomialRootWeight B.w e.1 h) • B.highestWeightVermaBasis hab ν e := by
  rw [highestWeightVermaBasis_apply, highestWeightVermaAction_ι_mk]
  let J := vermaIdeal H X (-ν)
  let a := orderedPBWMonomial B.b e.1
  have hCartan : ι (h : L) * a - (-ν h) • a ∈ J := by
    rw [Algebra.smul_def, ← sub_mul, ← LinearMap.neg_apply]
    exact cartan_mul_mem_vermaIdeal X (-ν) h a
  have hcartan : J.mkQ (ι (h : L) * a) = (-ν h) • J.mkQ a := by
    apply sub_eq_zero.mp
    rw [← map_smul, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero J).mpr hCartan
  have hcomm := commutatorMap_orderedPBWMonomial B.b B.w B.lie_eq h e.1
  change ι (h : L) * a - a * ι (h : L) = monomialRootWeight B.w e.1 h • a at hcomm
  have hmul : a * (-ι (h : L)) = monomialRootWeight B.w e.1 h • a - ι (h : L) * a := by
    rw [mul_neg, ← hcomm]
    abel
  change J.mkQ (a * (-ι (h : L))) = _
  rw [hmul, map_sub, map_smul, hcartan, neg_smul, sub_neg_eq_add, add_comm, add_smul]

end SortedWeightBasis

end Langlands.Algebra.HarishChandra
