import Langlands.Representation.NormalizedIntertwining.NormalizingFactor
import Langlands.Representation.NormalizedIntertwining.LanglandsPairShiftedFactors
import Langlands.Representation.NormalizedIntertwining.SpehBlockQuotientData
import Langlands.Representation.RankinSelberg.SquareIntegrableDataLFactorProof
import Langlands.Representation.RankinSelberg.SquareIntegrableDataPoleOrder

/-! Rankin–Selberg pair factors through square-integrable inducing data. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis PadicField.TopologicalData Polynomial RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance spehBlockPairFactorsTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

variable (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

section SingleBlock

variable {n t : ℕ}
  {π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
  {σ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)}

/-- For two irreducible essentially square-integrable blocks, the Langlands
pair polynomial is the Rankin–Selberg polynomial of the pair itself. -/
theorem IsBlockPairLPolynomial.toPadicRankLPolynomial {P : ℂ[X]}
    (hP : IsBlockPairLPolynomial.{uF, uV} F ψ ν π σ P)
    (hπ : Representation.IsIrreducible π.representation)
    (hσ : Representation.IsIrreducible σ.representation)
    (hπsi : F.canonicalTopologicalData.IsEssentiallySquareIntegrable π.representation)
    (hσsi : F.canonicalTopologicalData.IsEssentiallySquareIntegrable σ.representation) :
    IsPadicRankLPolynomial F ψ ν.val π.representation σ.representation P := by
  cases n with
  | zero => exact False.elim hP
  | succ n =>
    cases t with
    | zero => exact False.elim hP
    | succ t =>
      change IsLanglandsPairLPolynomial.{uF, uV, uV} F ψ ν.val π σ P at hP
      let d := SquareIntegrableLanglandsDatum.single n.succ_pos π hπ hπsi
      let e := SquareIntegrableLanglandsDatum.single t.succ_pos σ hσ hσsi
      have hd : d.IsLanglandsQuotient π :=
        SquareIntegrableLanglandsDatum.single_isLanglandsQuotient _ _ _ _ _
          (Representation.Equiv.refl π.representation)
      have he : e.IsLanglandsQuotient σ :=
        SquareIntegrableLanglandsDatum.single_isLanglandsQuotient _ _ _ _ _
          (Representation.Equiv.refl σ.representation)
      obtain ⟨P', Q, hP', hQ, hprod⟩ :=
        squareIntegrableDataLFactor.{uF, max uF uV, max uF uV} p F ψ ν n t d e π σ hd he
      change P' = ∏ (i : Fin 1), ∏ (j : Fin 1), Q i j at hprod
      rw [Fin.prod_univ_one (fun i : Fin 1 => ∏ j : Fin 1, Q i j),
        Fin.prod_univ_one (fun j : Fin 1 => Q (0 : Fin 1) j)] at hprod
      rw [hP.eq_of_saturated F ψ ν hP', hprod]
      exact hQ (0 : Fin 1) (0 : Fin 1)

/-- The Langlands epsilon certificate on two irreducible essentially
square-integrable blocks specializes to their Rankin–Selberg epsilon factor. -/
theorem IsBlockPairEpsilonFactor.toPadicRankEpsilonFactor {ε : ℂˣ × ℤ}
    (hε : IsBlockPairEpsilonFactor.{uF, uV} F ψ ν π σ ε)
    (hπ : Representation.IsIrreducible π.representation)
    (hσ : Representation.IsIrreducible σ.representation)
    (hπsi : F.canonicalTopologicalData.IsEssentiallySquareIntegrable π.representation)
    (hσsi : F.canonicalTopologicalData.IsEssentiallySquareIntegrable σ.representation) :
    IsPadicRankEpsilonFactor F ψ ν.val π.representation σ.representation ε := by
  cases n with
  | zero => exact False.elim hε
  | succ n =>
    cases t with
    | zero => exact False.elim hε
    | succ t =>
      change IsLanglandsPairEpsilonFactor.{uF, uV, uV} F ψ ν.val π σ ε at hε
      let d := SquareIntegrableLanglandsDatum.single n.succ_pos π hπ hπsi
      let e := SquareIntegrableLanglandsDatum.single t.succ_pos σ hσ hσsi
      have hd : d.IsLanglandsQuotient π :=
        SquareIntegrableLanglandsDatum.single_isLanglandsQuotient _ _ _ _ _
          (Representation.Equiv.refl π.representation)
      have he : e.IsLanglandsQuotient σ :=
        SquareIntegrableLanglandsDatum.single_isLanglandsQuotient _ _ _ _ _
          (Representation.Equiv.refl σ.representation)
      obtain ⟨b, hb, hprod⟩ := (hε.saturated F ψ ν).2.2 d e hd he
      change ε = epsilonFactorProduct (ι := Fin 1) (κ := Fin 1) b at hprod
      have hb₀ : IsPadicRankEpsilonFactor F ψ ν.val π.representation σ.representation
          (b (0 : Fin 1) (0 : Fin 1)) := hb (0 : Fin 1) (0 : Fin 1)
      rw [hprod]
      simpa only [epsilonFactorProduct, Fin.prod_univ_one, Fin.sum_univ_one, Prod.eta] using hb₀

end SingleBlock

section PairProducts

variable {n t : ℕ}
  {π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
  {σ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)}

private theorem eval_pairLPolynomial_of_temperedData {L : ℂ[X]}
    (hL : IsBlockPairLPolynomial.{uF, uV} F ψ ν π σ L)
    (d : TemperedLanglandsDatum.{max uF uV, uF} F.canonicalTopologicalData n)
    (e : TemperedLanglandsDatum.{max uF uV, uF} F.canonicalTopologicalData t)
    (hd : d.IsLanglandsQuotient π) (he : e.IsLanglandsQuotient σ)
    (P : Fin d.shape.length → Fin e.shape.length → ℂ[X])
    (hP : ∀ i j, IsPadicRankLPolynomial F ψ ν.val (d.blocks i).representation
      (e.blocks j).representation (P i j)) (s : ℂ) :
    L.eval (spectralPoint F.canonicalTopologicalData.residueCardinality s) =
      ∏ i, ∏ j, (P i j).eval (spectralPoint F.canonicalTopologicalData.residueCardinality
        (s + (d.exponent i : ℂ) + (e.exponent j : ℂ))) := by
  cases n with
  | zero => exact False.elim hL
  | succ n =>
    cases t with
    | zero => exact False.elim hL
    | succ t =>
      change IsLanglandsPairLPolynomial.{uF, uV, uV} F ψ ν.val π σ L at hL
      exact (hL.saturated F ψ ν).eval_eq_prod_realTwists F ψ ν d e hd he P hP s

private theorem monomial_pairEpsilonFactor_of_squareIntegrableData {ε : ℂˣ × ℤ}
    (hε : IsBlockPairEpsilonFactor.{uF, uV} F ψ ν π σ ε)
    (d : SquareIntegrableLanglandsDatum.{max uF uV, uF} F.canonicalTopologicalData n)
    (e : SquareIntegrableLanglandsDatum.{max uF uV, uF} F.canonicalTopologicalData t)
    (hd : d.IsLanglandsQuotient π) (he : e.IsLanglandsQuotient σ)
    (b : Fin d.shape.length → Fin e.shape.length → ℂˣ × ℤ)
    (hb : ∀ i j, IsPadicRankEpsilonFactor F ψ ν.val (d.blocks i).representation
      (e.blocks j).representation (b i j)) (s : ℂ) :
    epsilonMonomial F.canonicalTopologicalData.residueCardinality ε.1 ε.2 s =
      ∏ i, ∏ j, epsilonMonomial F.canonicalTopologicalData.residueCardinality (b i j).1 (b i j).2 s := by
  cases n with
  | zero => exact False.elim hε
  | succ n =>
    cases t with
    | zero => exact False.elim hε
    | succ t =>
      change IsLanglandsPairEpsilonFactor.{uF, uV, uV} F ψ ν.val π σ ε at hε
      exact (hε.saturated F ψ ν).monomial_eq_prod F ψ ν d e hd he b hb s

end PairProducts

section Speh

open Classification

local instance spehBlockPairFactorsGroup (n : ℕ) :
    IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

variable {d e : SpehDatum.{uF, uV} F F.canonicalTopologicalData}
  {S : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier)}
  {R : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear e.degree F.Carrier)}

/-- In the pair of two centered quotient data, the second list of exponents can
be indexed by the negatives of its original exponents. -/
theorem IsBlockPairLPolynomial.eval_eq_prod_of_centeredQuotients {L P : ℂ[X]}
    (hL : IsBlockPairLPolynomial.{uF, uV} F ψ ν S R L)
    (hd : d.IsDiscreteSeries) (he : e.IsDiscreteSeries)
    (hS : IsIrreducibleQuotient d.centeredInduced.representation S.representation)
    (hR : IsIrreducibleQuotient e.centeredInduced.representation R.representation)
    (hP : IsPadicRankLPolynomial F ψ ν.val d.delta.representation e.delta.representation P)
    (s : ℂ) :
    L.eval (spectralPoint F.canonicalTopologicalData.residueCardinality s) =
      ∏ i : Fin d.length, ∏ j : Fin e.length,
        P.eval (spectralPoint F.canonicalTopologicalData.residueCardinality
          (s + (d.exponent i : ℂ) - (e.exponent j : ℂ))) := by
  have h := eval_pairLPolynomial_of_temperedData F ψ ν hL
    (d.temperedLanglandsDatum hd) (e.temperedLanglandsDatum he)
    ((d.isLanglandsQuotient_iff hd S).mpr hS) ((e.isLanglandsQuotient_iff he R).mpr hR)
    (fun _ _ => P) (fun _ _ => hP) s
  change L.eval (spectralPoint F.canonicalTopologicalData.residueCardinality s) =
    ∏ i : Fin d.length, ∏ j : Fin e.length,
      P.eval (spectralPoint F.canonicalTopologicalData.residueCardinality
        (s + (d.exponent i : ℂ) + (e.exponent j : ℂ))) at h
  rw [h]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa only [Fin.revPerm_apply, SpehDatum.exponent_rev, Complex.ofReal_neg, sub_eq_add_neg]
    using (Equiv.prod_comp (Fin.revPerm (n := e.length))
      (fun j => P.eval (spectralPoint F.canonicalTopologicalData.residueCardinality
        (s + (d.exponent i : ℂ) + (e.exponent j : ℂ))))).symm

/-- The epsilon monomial of two centered quotients is the product over the
constituent pairs with their centered parameter differences. -/
theorem IsBlockPairEpsilonFactor.monomial_eq_prod_of_centeredQuotients {ε b : ℂˣ × ℤ}
    (hε : IsBlockPairEpsilonFactor.{uF, uV} F ψ ν S R ε)
    (hd : d.IsDiscreteSeries) (he : e.IsDiscreteSeries)
    (hS : IsIrreducibleQuotient d.centeredInduced.representation S.representation)
    (hR : IsIrreducibleQuotient e.centeredInduced.representation R.representation)
    (hb : IsPadicRankEpsilonFactor F ψ ν.val d.delta.representation e.delta.representation b)
    (s : ℂ) :
    epsilonMonomial F.canonicalTopologicalData.residueCardinality ε.1 ε.2 s =
      ∏ i : Fin d.length, ∏ j : Fin e.length,
        epsilonMonomial F.canonicalTopologicalData.residueCardinality b.1 b.2
          (s + (d.exponent i : ℂ) - (e.exponent j : ℂ)) := by
  let D := d.squareIntegrableLanglandsDatum hd
  let E := e.squareIntegrableLanglandsDatum he
  have hD : D.IsLanglandsQuotient S := hS
  have hE : E.IsLanglandsQuotient R := hR
  have hex (i : Fin d.length) (j : Fin e.length) :=
    hb.exists_twist_real F ψ ν (d.exponent i) (e.exponent j)
  let c (i : Fin d.length) (j : Fin e.length) := (hex i j).choose
  have hc : ∀ i j, IsPadicRankEpsilonFactor F ψ ν.val (D.blocks i).representation
      (E.blocks j).representation (c i j) :=
    fun i j => (hex i j).choose_spec.1
  have h := monomial_pairEpsilonFactor_of_squareIntegrableData F ψ ν hε D E hD hE c hc s
  rw [h]
  refine Finset.prod_congr rfl fun i _ => ?_
  calc
    _ = ∏ j : Fin e.length,
        epsilonMonomial F.canonicalTopologicalData.residueCardinality b.1 b.2
          (s + (d.exponent i : ℂ) + (e.exponent j : ℂ)) :=
      Finset.prod_congr rfl fun j _ => (hex i j).choose_spec.2 s
    _ = _ := by
      simpa only [Fin.revPerm_apply, SpehDatum.exponent_rev, Complex.ofReal_neg, sub_eq_add_neg]
        using (Equiv.prod_comp (Fin.revPerm (n := e.length))
          (fun j => epsilonMonomial F.canonicalTopologicalData.residueCardinality b.1 b.2
            (s + (d.exponent i : ℂ) + (e.exponent j : ℂ)))).symm

end Speh

end Langlands.NormalizedIntertwining
