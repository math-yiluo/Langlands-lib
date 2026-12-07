import Langlands.BaseChange.CyclicInductionFundamentalLemmaStatement
import Langlands.BaseChange.UnramifiedInductionHeckeHom
import Langlands.BaseChange.CyclicInductionAlgebraMatching
import Langlands.BaseChange.CyclicInductionAlgebraFactorCovariance
import Langlands.BaseChange.NormalizedParabolicConstantTerm

/-! # Unit matching for unramified cyclic induction from the fundamental lemma -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure Correspondence Langlands.Unramified

universe u v

section Uniqueness

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [MeasurableSpace (GeneralLinear n F)]
  [BorelSpace (GeneralLinear n F)]

/-- Two Haar measures on `GL_n(F)` giving `GL_n(𝒪_F)` volume one are equal. -/
theorem haar_eq_of_standardMaximalCompact (μ ν : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
    [ν.IsHaarMeasure] (hμ : μ (standardMaximalCompact F n : Set (GeneralLinear n F)) = 1)
    (hν : ν (standardMaximalCompact F n : Set (GeneralLinear n F)) = 1) : μ = ν := by
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  have h := isMulLeftInvariant_eq_smul μ ν
  have hc : haarScalarFactor μ ν = 1 := by
    have h1 := congrArg (fun m : Measure (GeneralLinear n F) =>
      m (standardMaximalCompact F n : Set (GeneralLinear n F))) h
    simp only [Measure.smul_apply, hμ, hν, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact_mod_cast h1.symm
  rw [h, hc, one_smul]

end Uniqueness

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime]

/-- The spherical subgroup of `GL_{r+1}(F)` is `standardMaximalCompact`. -/
theorem coe_sphericalOpenSubgroup (F : PadicField.{u} p) (r : ℕ) :
    (sphericalOpenSubgroup F r : Set (GeneralLinear (r + 1) F.Carrier)) =
      (standardMaximalCompact F.Carrier (r + 1) : Set (GeneralLinear (r + 1) F.Carrier)) := by
  ext g
  change g ∈ Conductor.integralSubgroup (ValuativeRel.valuation F.Carrier).integer r ↔ _
  rw [Conductor.mem_integralSubgroup]
  exact (GeneralLinearGroup.mem_integralSubgroup _ _ g).symm

/-- The unit of the spherical Hecke algebra is the indicator of `GL_{r+1}(𝒪_F)`. -/
theorem sphericalHeckeAlgebra_one_eq_indicator (F : PadicField.{u} p) (r : ℕ) :
    ⇑(1 : SphericalHeckeAlgebra F r) =
      (standardMaximalCompact F.Carrier (r + 1) : Set (GeneralLinear (r + 1) F.Carrier)).indicator
        1 := by
  funext g
  rw [← standardHeckeElement_zero, standardHeckeElement_apply, standardDiagonal_zero]
  have hset : Hecke.TestFunction.doubleCosetSet (sphericalOpenSubgroup F r) 1 =
      (standardMaximalCompact F.Carrier (r + 1) : Set (GeneralLinear (r + 1) F.Carrier)) := by
    rw [← coe_sphericalOpenSubgroup]
    ext x
    rw [Hecke.TestFunction.mem_doubleCosetSet]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [mul_one]
      exact (sphericalOpenSubgroup F r).mul_mem ha hb
    · intro hx
      exact ⟨x, hx, 1, (sphericalOpenSubgroup F r).one_mem, by rw [mul_one, mul_one]⟩
  rw [hset]
  rfl

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

set_option backward.isDefEq.respectTransparency false in
/-- **Unit matching from the fundamental lemma.** Let `Q/P` be an unramified cyclic extension
of degree `d` of finite extensions of `ℚ_p`, with generator `σ₀`, `κ` a character of `P^×` with
kernel the norm group of `Q`, `bas` an integral basis of `Q` over `P`, `e₀` a unit of `Q` with
`σ₀ e₀ = (-1)^{n(d-1)} e₀`, and `n d < p`. The fundamental lemma implies that the characteristic
functions of `GL_{nd}(𝒪_P)` and `GL_n(𝒪_Q)` match, for the weight `κ ∘ det`, the cyclic
induction transfer factor and every pair of Haar measures giving these subgroups volume one. -/
theorem areWeightedTransferMatching_unit_of_fundamentalLemma
    (hFL : CyclicInductionFundamentalLemmaStatement.{u, v})
    (P : PadicField.{u} p) (Q : PadicField.{v} p)
    [Algebra P.Carrier Q.Carrier] [IsScalarTower (Padic p) P.Carrier Q.Carrier]
    [FiniteDimensional P.Carrier Q.Carrier]
    (σ₀ : Q.Carrier ≃ₐ[P.Carrier] Q.Carrier) {d n : ℕ} (hn : 0 < n) (hσ : IsCyclicAlgebra σ₀ d)
    (hram : Q.canonicalTopologicalData.ramificationIndex =
      P.canonicalTopologicalData.ramificationIndex)
    (hp : n * d < p) (κ : P.Carrierˣ →* Circle)
    (hκ : κ.ker = LocalClassField.normSubgroup P.Carrier Q.Carrier)
    (bas : Module.Basis (Fin d) P.Carrier Q.Carrier)
    (hbas : ∀ x : Q.Carrier, LocalField.residueNormalizedAbsoluteValue Q.Carrier x ≤ 1 ↔
      ∀ i, LocalField.residueNormalizedAbsoluteValue P.Carrier (bas.repr x i) ≤ 1)
    (e₀ : Q.Carrier) (he₀ : LocalField.residueNormalizedAbsoluteValue Q.Carrier e₀ = 1)
    (hEig : σ₀ e₀ = (-1) ^ (n * (d - 1)) * e₀)
    (μG : Measure (GeneralLinear (n * d) P.Carrier)) [μG.IsHaarMeasure]
    (μH : Measure (GeneralLinear n Q.Carrier)) [μH.IsHaarMeasure]
    (hμG : μG (standardMaximalCompact P.Carrier (n * d) :
      Set (GeneralLinear (n * d) P.Carrier)) = 1)
    (hμH : μH (standardMaximalCompact Q.Carrier n : Set (GeneralLinear n Q.Carrier)) = 1) :
    AreWeightedTransferMatching (algebraRestrictionEmbedding bas n)
      (κ.comp GeneralLinear.determinant)
      (algebraInductionTransferFactor
        (LocalField.residueNormalizedAbsoluteValue P.Carrier).toMonoidHom bas κ σ₀ e₀)
      μG μH ((standardMaximalCompact P.Carrier (n * d) :
        Set (GeneralLinear (n * d) P.Carrier)).indicator 1)
      ((standardMaximalCompact Q.Carrier n : Set (GeneralLinear n Q.Carrier)).indicator 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hd : 0 < d := Module.finrank_pos.trans_eq hσ.2.1
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd.ne'
  let rG : ℕ := (r + 1) * e + r
  have hnG : rG + 1 = (r + 1) * (e + 1) := rfl
  obtain ⟨B, hB, -⟩ := unramifiedInductionHeckeHom p P Q (e + 1) rG r hnG
  have hmatch := hFL p P Q σ₀ (e + 1) rG r hnG hσ hram hp κ hκ bas hbas e₀ he₀ hEig B hB 1
  have hB1 : B 1 = 1 := map_one B
  have hreindex : ⇑(Units.mapEquiv (Matrix.reindexAlgEquiv P.Carrier P.Carrier
      (finCongr hnG)).toMulEquiv) = id := by
    funext g
    exact Units.ext (Matrix.ext fun i j => rfl)
  have hreindex' : ⇑(Units.mapEquiv (Matrix.reindexAlgEquiv P.Carrier P.Carrier
      (finCongr hnG)).toMulEquiv).symm = id := by
    funext g
    exact Units.ext (Matrix.ext fun i j => rfl)
  have hG : sphericalHaar P rG = μG := by
    refine haar_eq_of_standardMaximalCompact _ _ ?_ hμG
    rw [← coe_sphericalOpenSubgroup]
    exact sphericalHaar_self P rG
  have hH : sphericalHaar Q r = μH := by
    refine haar_eq_of_standardMaximalCompact _ _ ?_ hμH
    rw [← coe_sphericalOpenSubgroup]
    exact sphericalHaar_self Q r
  have hfactor : algebraInductionTransferFactor
      (LocalField.residueNormalizedAbsoluteValue P.Carrier).toMonoidHom bas κ σ₀ e₀ =
      inductionTransferFactor (m := r + 1) bas κ σ₀ e₀ := by
    funext γ
    exact algebraInductionTransferFactor_eq_inductionTransferFactor bas κ σ₀ e₀ γ
  rw [hfactor, algebraRestrictionEmbedding_eq_restrictionEmbedding]
  refine (areWeightedTransferMatching_iff_areKappaMatching _ _ _ _ _ _ _ _).mpr ?_
  convert hmatch using 1
  · rw [hreindex, Measure.map_id, hG]
  · exact hH.symm
  · rw [hreindex', Function.comp_id]
    exact (sphericalHeckeAlgebra_one_eq_indicator P rG).symm
  · rw [hB1]
    exact (sphericalHeckeAlgebra_one_eq_indicator Q r).symm

set_option backward.isDefEq.respectTransparency false in
/-- Unit matching for unramified cyclic induction from the fundamental lemma (Henniart–Herb
§7.8). Assume `CyclicInductionFundamentalLemmaStatement`. Let `Q/P` be an unramified cyclic
extension of degree `d` of finite extensions of `ℚ_p` with generator `σ₀`, `n > 0` with
`n d < p`, `κ` a character of `P^×` with kernel the norm group of `Q`, `bas` a `P`-basis of `Q`
characterizing the integers of `Q` by integral coordinates, and `e₀` a unit of `Q` with
`σ₀ e₀ = (-1)^{n(d-1)} e₀`. Then for all Haar measures on `GL_{nd}(P)` and `GL_n(Q)` giving
`GL_{nd}(𝒪_P)` and `GL_n(𝒪_Q)` volume one, the characteristic functions of these subgroups
match for the restriction embedding along `bas`, the weight `κ ∘ det` and the cyclic induction
transfer factor `algebraInductionTransferFactor` of `bas`, `κ`, `σ₀`, `e₀`. -/
def CyclicInductionFieldUnitMatchingStatement : Prop :=
  CyclicInductionFundamentalLemmaStatement.{u, v} →
  ∀ (p : ℕ) [Fact p.Prime] (P : PadicField.{u} p) (Q : PadicField.{v} p)
    [Algebra P.Carrier Q.Carrier] [IsScalarTower (Padic p) P.Carrier Q.Carrier]
    [FiniteDimensional P.Carrier Q.Carrier]
    (σ₀ : Q.Carrier ≃ₐ[P.Carrier] Q.Carrier) (d n : ℕ), 0 < n → IsCyclicAlgebra σ₀ d →
    Q.canonicalTopologicalData.ramificationIndex =
      P.canonicalTopologicalData.ramificationIndex →
    n * d < p →
    ∀ κ : P.Carrierˣ →* Circle, κ.ker = LocalClassField.normSubgroup P.Carrier Q.Carrier →
    ∀ bas : Module.Basis (Fin d) P.Carrier Q.Carrier,
      (∀ x : Q.Carrier, LocalField.residueNormalizedAbsoluteValue Q.Carrier x ≤ 1 ↔
        ∀ i, LocalField.residueNormalizedAbsoluteValue P.Carrier (bas.repr x i) ≤ 1) →
    ∀ e₀ : Q.Carrier, LocalField.residueNormalizedAbsoluteValue Q.Carrier e₀ = 1 →
      σ₀ e₀ = (-1) ^ (n * (d - 1)) * e₀ →
    ∀ (μG : Measure (GeneralLinear (n * d) P.Carrier)) (μH : Measure (GeneralLinear n Q.Carrier)),
      μG.IsHaarMeasure → μH.IsHaarMeasure →
      μG (standardMaximalCompact P.Carrier (n * d) : Set (GeneralLinear (n * d) P.Carrier)) = 1 →
      μH (standardMaximalCompact Q.Carrier n : Set (GeneralLinear n Q.Carrier)) = 1 →
      AreWeightedTransferMatching (algebraRestrictionEmbedding bas n)
        (κ.comp GeneralLinear.determinant)
        (algebraInductionTransferFactor
          (LocalField.residueNormalizedAbsoluteValue P.Carrier).toMonoidHom bas κ σ₀ e₀)
        μG μH ((standardMaximalCompact P.Carrier (n * d) :
          Set (GeneralLinear (n * d) P.Carrier)).indicator 1)
        ((standardMaximalCompact Q.Carrier n : Set (GeneralLinear n Q.Carrier)).indicator 1)

/-- Proof of `CyclicInductionFieldUnitMatchingStatement` by
`areWeightedTransferMatching_unit_of_fundamentalLemma`. -/
theorem cyclicInductionFieldUnitMatching : CyclicInductionFieldUnitMatchingStatement.{u, v} := by
  intro hFL p _ P Q _ _ _ σ₀ d n hn hσ hram hp κ hκ bas hbas e₀ he₀ hEig μG μH _ _ hμG hμH
  exact areWeightedTransferMatching_unit_of_fundamentalLemma hFL P Q σ₀ hn hσ hram hp κ hκ bas
    hbas e₀ he₀ hEig μG μH hμG hμH

end Langlands.BaseChange
