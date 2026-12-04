import Langlands.Representation.RankinSelberg.UnitarySupercuspidalPairGammaOrder
import Langlands.Representation.RankinSelberg.ComponentFactorComparisonProof
import Langlands.Representation.RankinSelberg.TemperedLFactorGamma
import Langlands.Representation.RankinSelberg.PadicGenericGammaExpression

/-! # Gamma orders at zero for components of unitary supercuspidal inductions -/

noncomputable section

universe uF uV uW uV₂ uW₂

set_option autoImplicit false

namespace Langlands.RankinSelberg

open GeneralLinear HarmonicAnalysis LocalFactor Polynomial Whittaker TemperedLFactorGamma
open scoped Classical

/-- The root multiplicity of a finite product of nonzero polynomials is the sum
of the root multiplicities. -/
theorem rootMultiplicity_finsetProd {ι : Type*} (s : Finset ι) (f : ι → ℂ[X])
    (hf : ∀ i ∈ s, f i ≠ 0) (x : ℂ) :
    (∏ i ∈ s, f i).rootMultiplicity x = ∑ i ∈ s, (f i).rootMultiplicity x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      rootMultiplicity_mul (mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr hs)), ih hs]

set_option maxHeartbeats 1600000 in
/-- Let `π` be an irreducible component of `A₁ × ⋯ × A_k` and `σ` one of
`B₁ × ⋯ × B_l`, for unitarizable supercuspidal blocks `A_i`, `B_j` of
`GL_{m_i+1}` and `GL_{n_j+1}` over a p-adic field. The order at `s = 0` of the
symmetric gamma factor of `(π, σ)` is the number of block pairs `(i, j)` with
`A_i` isomorphic to the contragredient of `B_j`. -/
theorem unitarySupportPairGammaOrder
    (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {r t k l : ℕ} (m : Fin k → ℕ) (n : Fin l → ℕ)
    (hm : ∑ i, (m i + 1) = r + 1) (hn : ∑ j, (n j + 1) = t + 1) :
    letI := F.canonicalTopologicalData.topology
    ∀ (A : ∀ i, SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := m i + 1))
      (B : ∀ j, SupercuspidalRep.{uF, uW} (F := F.Carrier) (n := n j + 1)),
      (∀ i, IsUnitarizable (A i).obj.representation) →
      (∀ j, IsUnitarizable (B j).obj.representation) →
      ∀ {V₂ : Type uV₂} [AddCommGroup V₂] [Module ℂ V₂]
        {W₂ : Type uW₂} [AddCommGroup W₂] [Module ℂ W₂]
        (π : Representation ℂ (Langlands.GeneralLinear (r + 1) F.Carrier) V₂)
        (σ : Representation ℂ (Langlands.GeneralLinear (t + 1) F.Carrier) W₂),
        IsIrreducibleComponent (F.canonicalNormalizedProductInduced (succBlockShape m hm)
          fun i => (A i).obj.representation) π →
        IsIrreducibleComponent (F.canonicalNormalizedProductInduced (succBlockShape n hn)
          fun j => (B j).obj.representation) σ →
        ∀ G : RatFunc ℂ, IsPadicSymmetricGammaFactor F ψ ν.val π σ G →
          meromorphicOrderAt
              (rationalSpectralValue F.canonicalTopologicalData.residueCardinality G) 0 =
            ((∑ i, ∑ j, if IsRankContragredient (A i).obj.representation
                (B j).obj.representation then (1 : ℤ) else 0 : ℤ) : WithTop ℤ) := by
  classical
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro A B hAu hBu V₂ _ _ W₂ _ _ π σ hπ hσ G hG
  let q := T.residueCardinality
  have hAg (i : Fin k) : IsGeneric ψ (m i) (A i).obj.representation :=
    SupercuspidalLFactorCharacterization.isGeneric_of_isSupercuspidal F ψ (m i) (A i).obj
      (A i).property.1 (A i).property.2
  have hBg (j : Fin l) : IsGeneric ψ (n j) (B j).obj.representation :=
    SupercuspidalLFactorCharacterization.isGeneric_of_isSupercuspidal F ψ (n j) (B j).obj
      (B j).property.1 (B j).property.2
  have hAw (i : Fin k) := isOfWhittakerType_of_isGeneric F (hAg i)
  have hBw (j : Fin l) := isOfWhittakerType_of_isGeneric F (hBg j)
  obtain ⟨H, hH, hHind⟩ := TemperedLFactorGamma.gamma_doubleProduct F ψ ν m n hm hn
    (fun i => (A i).obj.representation) (fun j => (B j).obj.representation) hAw hBw
  have hAind := normalizedProductWhittakerType p F ψ r k m hm _ hAw
  have hBind := normalizedProductWhittakerType p F ψ t l n hn _ hBw
  have hGH : G = ∏ i, ∏ j, H i j :=
    (componentFactorComparison p F ψ ν.val r t π σ _ _ hAind.1.1 hBind.1.1 hπ hσ).1
      _ _ hG hHind
  let Q (i : Fin k) (j : Fin l) : ℂ[X] :=
    genericSymmetricLPolynomial F ψ ν.val (A i).obj.representation (B j).obj.representation
      (hAg i) (hBg j)
  let QD (i : Fin k) (j : Fin l) : ℂ[X] :=
    genericSymmetricDualLPolynomial F ψ ν.val (A i).obj.representation
      (B j).obj.representation (hAg i) (hBg j)
  let e (i : Fin k) (j : Fin l) : ℂˣ × ℤ :=
    genericSymmetricEpsilonData F ψ ν.val ν.property (A i).obj.representation
      (B j).obj.representation (hAg i) (hBg j)
  have hQ0 (i : Fin k) (j : Fin l) : Q i j ≠ 0 :=
    ne_zero_of_coeff_zero_eq_one (genericSymmetricLPolynomial_coeff_zero F ψ ν.val _ _ _ _)
  have hQD0 (i : Fin k) (j : Fin l) : QD i j ≠ 0 :=
    ne_zero_of_coeff_zero_eq_one (genericSymmetricDualLPolynomial_coeff_zero F ψ ν.val _ _ _ _)
  have hblock (i : Fin k) (j : Fin l) : H i j =
      rationalGammaExpression (residueReflection F) (e i j).1 (e i j).2 (Q i j) (QD i j) :=
    (genericSymmetricGammaFactor_eq F ψ ν.val ν.property _ _ (hAg i) (hBg j) (hH i j)).symm.trans
      (genericSymmetricGammaFactor_eq_expression F ψ ν.val ν.property _ _ (hAg i) (hBg j))
  have hprod : rationalGammaExpression (residueReflection F)
      (∏ i, ∏ j, (e i j).1) (∑ i, ∑ j, (e i j).2) (∏ i, ∏ j, Q i j) (∏ i, ∏ j, QD i j) =
        ∏ i, ∏ j, H i j := by
    rw [rationalGammaExpression_prod]
    simp_rw [rationalGammaExpression_prod, ← hblock]
  have hQprod : (∏ i, ∏ j, Q i j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => hQ0 i j
  have hQDprod : (∏ i, ∏ j, QD i j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => hQD0 i j
  have htotal := meromorphicOrderAt_rationalGammaExpression q T.residueCardinality_gt_one
    (residueReflection F) (∏ i, ∏ j, (e i j).1) (coe_residueReflection F)
    (∑ i, ∑ j, (e i j).2) _ _ hQprod hQDprod 0
  have hint (i : Fin k) (j : Fin l) :
      (if IsRankContragredient (A i).obj.representation (B j).obj.representation then
          (1 : ℤ) else 0) =
        ((Q i j).rootMultiplicity (spectralPoint q 0) : ℤ) -
          ((QD i j).rootMultiplicity (spectralPoint q (1 - 0)) : ℤ) := by
    have hord := (unitarySupercuspidalPairGammaOrder p F ψ ν (m i) (n j) (A i) (B j)
      (hAu i) (hBu j) (H i j) (hH i j)).2.2
    rw [hblock i j, meromorphicOrderAt_rationalGammaExpression q T.residueCardinality_gt_one
      (residueReflection F) (e i j).1 (coe_residueReflection F) (e i j).2 _ _
      (hQ0 i j) (hQD0 i j) 0] at hord
    apply WithTop.coe_injective
    rw [hord]
    split_ifs <;> rfl
  rw [hGH, ← hprod, htotal]
  apply congrArg (fun x : ℤ => (x : WithTop ℤ))
  rw [rootMultiplicity_finsetProd _ _ (fun i _ => Finset.prod_ne_zero_iff.mpr
      fun j _ => hQ0 i j),
    rootMultiplicity_finsetProd _ _ (fun i _ => Finset.prod_ne_zero_iff.mpr
      fun j _ => hQD0 i j)]
  simp_rw [rootMultiplicity_finsetProd _ _ (fun j _ => hQ0 _ j),
    rootMultiplicity_finsetProd _ _ (fun j _ => hQD0 _ j), hint]
  push_cast
  simp_rw [Finset.sum_sub_distrib]

end Langlands.RankinSelberg
