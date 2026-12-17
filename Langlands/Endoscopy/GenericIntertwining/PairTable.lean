import Langlands.Endoscopy.GenericIntertwining.TwoBlock
import Langlands.Representation.NormalizedIntertwining.CocycleRegular
import Langlands.Representation.Classification.SquareIntegrableLanglandsClassificationReduction
import Langlands.Representation.RankinSelberg.LanglandsPairLFactorExistenceProof
import Langlands.Representation.RankinSelberg.AdjacentRankLargeTwistLDivisibility
import Langlands.Weil.Representation.IsomorphismInvarianceProof

/-! # Ordered pairs of tempered blocks -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open GeneralLinear NormalizedIntertwining RankinSelberg Classification CategoryTheory
open HarmonicAnalysis _root_.Polynomial Plancherel ProductLeviChamber

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

variable {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {N : ℕ} {B : BlockShape N}

/-- A common table for all orders of the blocks, including pairs that are
not inversions. The entry `P i j` gives `L(s, πᵢ × πⱼᵛ)` by reciprocation. -/
structure PairTable (F : PadicField.{u} p) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (π : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (P : Fin B.length → Fin B.length → ℂ[X]) : Prop where
  tempered : ∀ i, (π i).representation.IsIrreducible ∧
    F.canonicalTopologicalData.IsTempered (π i).representation
  pair : ∀ i j, IsBlockPairLPolynomial.{u,v} F ψ ν (π i) (contragredientBlock π j) (P i j)

namespace PairTable

private theorem quotient_of_iso {n : ℕ}
    {d : PadicField.TopologicalData.TemperedLanglandsDatum.{v,u} F.canonicalTopologicalData n}
    {A A' : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n F.Carrier)}
    (f : A ≅ A') (h : d.IsLanglandsQuotient A) : d.IsLanglandsQuotient A' := by
  let e := SmoothRep.equivOfIso f
  obtain ⟨hirr, q, hq⟩ := h
  exact ⟨(Weil.IsomorphismInvariance.irreducible_iff e).mp hirr,
    e.toIntertwiningMap.comp q, e.surjective.comp hq⟩

/-- Transport both entries through rank equalities and isomorphisms, taking
smooth duals on the second entry. -/
theorem transport {n m n' m' : ℕ}
    {A : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n F.Carrier)}
    {D : SmoothRep.{0,u,max u v} ℂ (GeneralLinear m F.Carrier)}
    {A' : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n' F.Carrier)}
    {D' : SmoothRep.{0,u,max u v} ℂ (GeneralLinear m' F.Carrier)} {Q : ℂ[X]}
    (eA : RankIso A A') (eD : RankIso D D')
    (h : IsBlockPairLPolynomial.{u,v} F ψ ν A D.contragredient Q) :
    IsBlockPairLPolynomial.{u,v} F ψ ν A' D'.contragredient Q := by
  obtain ⟨rfl, ⟨f⟩⟩ := eA
  obtain ⟨rfl, ⟨g⟩⟩ := eD
  cases n with
  | zero => exact False.elim h
  | succ n =>
    cases m with
    | zero => exact False.elim h
    | succ m =>
      let d : D'.contragredient ≅ D.contragredient := SmoothRep.contragredientIso g
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hP⟩ := h
      exact ⟨⟨a, quotient_of_iso f ha⟩, ⟨b, quotient_of_iso d.symm hb⟩,
        fun x y hx hy => hP x y (quotient_of_iso f.symm hx) (quotient_of_iso d hy)⟩

/-- Reversal identifies the entry for the dual pair in the gamma factor. -/
theorem swap {n m : ℕ} {A : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n F.Carrier)}
    {D : SmoothRep.{0,u,max u v} ℂ (GeneralLinear m F.Carrier)} {Q : ℂ[X]}
    (h : IsBlockPairLPolynomial.{u,v} F ψ ν A D Q) :
    IsBlockPairLPolynomial.{u,v} F ψ ν D A Q := by
  cases n with
  | zero => exact False.elim h
  | succ n =>
    cases m with
    | zero => exact False.elim h
    | succ m =>
      obtain ⟨ha, hb, hP⟩ := h
      exact ⟨hb, ha, fun x y hx hy =>
        (Padic.isPadicSymmetricLPolynomial_comm F ψ ν.val _ _ Q).mp (hP y x hy hx)⟩

variable {π : Blocks.{u,max u v} F.canonicalTopologicalData B}
    {P : Fin B.length → Fin B.length → ℂ[X]}

private theorem dual_tempered (hπ : ∀ i, (π i).representation.IsIrreducible ∧
    F.canonicalTopologicalData.IsTempered (π i).representation) (j : Fin B.length) :
    (contragredientBlock π j).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (contragredientBlock π j).representation := by
  exact ⟨(SmoothRep.isIrreducible_contragredient_iff (compactOpen_cofinal F _ _) (π j)
    (hπ j).2.isAdmissible).2 (hπ j).1, (hπ j).2.smoothContragredient⟩

private theorem pair_exists (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {A : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n F.Carrier)}
    {D : SmoothRep.{0,u,max u v} ℂ (GeneralLinear m F.Carrier)}
    (hA : A.representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered A.representation)
    (hD : D.representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered D.representation) :
    ∃ Q, IsBlockPairLPolynomial.{u,v} F ψ ν A D Q := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact langlandsPairLFactorExistence.{u,v,v} p F ψ ν r t A D
    hA.1 hA.2.isAdmissible hD.1 hD.2.isAdmissible

/-- Existence uses the pair L-factor theorem for irreducible admissible representations. -/
theorem exists_of_tempered (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation) :
    ∃ P, PairTable.{u,v} F ψ ν π P := by
  have h (i j : Fin B.length) := pair_exists.{u,v} ν (B.positive i) (B.positive j)
    (A := π i) (D := contragredientBlock π j) (hπ i) (dual_tempered hπ j)
  choose P hP using h
  exact ⟨P, hπ, hP⟩

/-- Every reciprocal polynomial in the table is nonzero at the shift one. -/
theorem shifted (h : PairTable.{u,v} F ψ ν π P) (i j : Fin B.length) :
    TwoBlock.reciprocal F (P i j) 1 ≠ 0 := by
  obtain ⟨hir, ht⟩ := dual_tempered h.tempered j
  apply TemperedStrict.isBlockPairLPolynomial_poleFree (h.pair i j)
    (h.tempered i).1 (h.tempered i).2 hir ht
  have hq := F.canonicalTopologicalData.residueCardinality_gt_one
  have hq0 : 0 < F.canonicalTopologicalData.residueCardinality := by omega
  rw [spectralPoint, Complex.norm_natCast_cpow_of_pos hq0, Complex.neg_re, Complex.one_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hq) (by norm_num)

end PairTable

end Langlands.Endoscopy.GenericIntertwining
