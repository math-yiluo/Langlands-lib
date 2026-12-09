import Langlands.Representation.NormalizedIntertwining.CocycleGammaLevi
import Langlands.Representation.NormalizedIntertwining.CocycleLeviSide
import Langlands.Correspondence.AutomorphicActualGamma
import Langlands.Representation.RankinSelberg.GenericLanglandsPairEpsilonFactorComparisonProof
import Langlands.Representation.RankinSelberg.LanglandsPairEpsilonBlockExistence
import Langlands.Representation.Smooth.Schur.Proof

/-! # Gamma composition for square-integrable blocks from Levi local coefficients (proof) -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory RankinSelberg Polynomial

universe uF uV

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local instance gammaLeviTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance gammaLeviValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance gammaLeviLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance gammaLeviMeasurableSpace : MeasurableSpace F.Carrier := borel F.Carrier
local instance gammaLeviBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩

/-- An irreducible admissible smooth representation of `GL_r(F)` has a central character. -/
theorem exists_hasScalarCharacter_of_irreducible {r : ℕ}
    (A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r F.Carrier))
    (hi : Representation.IsIrreducible A.representation) (ha : A.IsAdmissible) :
    ∃ ω : F.Carrierˣ →* ℂˣ,
      Classification.HasScalarCharacter A.representation GeneralLinear.scalar ω := by
  have := F.canonicalTopologicalData.generalLinearTopologicalGroup r
  obtain ⟨χ, ⟨_, hχ⟩, _⟩ := admissibleSchur_centralCharacter A.representation ha hi
  exact ⟨χ.comp scalarToCenter, fun z w => hχ (scalarToCenter z) w⟩

/-- A certified pair gamma factor `IsBlockPairGammaFactor` of a generic block `A` and the
contragredient of a generic block `D` is the symmetric gamma factor of `(A, D̃)`. -/
theorem isPadicSymmetricGammaFactor_of_isBlockPairGammaFactor
    {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ} {m n : ℕ}
    {A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m + 1) F.Carrier)}
    {D : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n + 1) F.Carrier)}
    (hA : IsGeneric ψ m A.representation) (hD : IsGeneric ψ n D.representation)
    {G : RationalFunctions}
    (hG : letI := F.canonicalTopologicalData.generalLinearTopologicalGroup (n + 1)
      IsBlockPairGammaFactor.{uF, uV} F ψ ν A D.contragredient G) :
    IsPadicSymmetricGammaFactor F ψ ν.val A.representation
      (smoothContragredient D.representation) G := by
  obtain ⟨e, P, Pd, he, hP, hPd, rfl⟩ := hG
  obtain ⟨hd, hd', hall⟩ := hPd
  exact isPadicSymmetricGammaFactor_of_langlandsFactors
    genericLanglandsPairEpsilonFactorComparison hA (isGeneric_contragredient hD) hP
    ⟨hd, hd', fun d d' h h' => (isPadicSymmetricLPolynomial_characterChange (-1)).mpr
      (hall d d' h h')⟩ he

end Padic

/-- **Square-integrable gamma composition from Levi local coefficients.** -/
theorem squareIntegrableGammaCompositionLeviReduction :
    SquareIntegrableGammaCompositionLeviReductionStatement.{uF, uV} := by
  intro hLevi p _ F ψ ν m n hm hn π hπ
  obtain _ | m := m
  · exact absurd hm (lt_irrefl 0)
  obtain _ | n := n
  · exact absurd hn (lt_irrefl 0)
  obtain rfl : hm = Nat.succ_pos m := rfl
  obtain rfl : hn = Nat.succ_pos n := rfl
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.valuativeRel
  let := F.canonicalTopologicalData.localField
  let := NormalizedIntertwining.isTopologicalRing F.canonicalTopologicalData
  let := F.canonicalTopologicalData.secondCountableTopology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let := ν.val.isAddHaar
  let := ν.val.regular
  have hν : SigmaFinite ν.val.measure := inferInstance
  obtain ⟨π₀, π₁, rfl⟩ :
      ∃ (a : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m + 1) F.Carrier))
        (b : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n + 1) F.Carrier)),
        π = Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) a b :=
    ⟨π 0, π 1, funext (Fin.cases rfl (Fin.cases rfl finZeroElim))⟩
  have h₀ : Representation.IsIrreducible π₀.representation ∧ π₀.IsAdmissible ∧
      F.canonicalTopologicalData.IsEssentiallySquareIntegrable π₀.representation := hπ 0
  have h₁ : Representation.IsIrreducible π₁.representation ∧ π₁.IsAdmissible ∧
      F.canonicalTopologicalData.IsEssentiallySquareIntegrable π₁.representation := hπ 1
  have hg₀ := essentiallySquareIntegrable_isGeneric F F.canonicalTopologicalData m π₀
    h₀.1 h₀.2.2 ψ
  have hg₁ := essentiallySquareIntegrable_isGeneric F F.canonicalTopologicalData n π₁
    h₁.1 h₁.2.2 ψ
  obtain ⟨ω₀, hω₀⟩ := exists_hasScalarCharacter_of_irreducible π₀ h₀.1 h₀.2.1
  obtain ⟨ω₁, hω₁⟩ := exists_hasScalarCharacter_of_irreducible π₁ h₁.1 h₁.2.1
  obtain ⟨C₁, G₁', hC₁, hG₁', hCG₁⟩ :=
    hLevi p F ψ ν m n π₀.representation π₁.representation hg₀ hg₁ ω₁ hω₁
  obtain ⟨C₂, G₂', hC₂, hG₂', hCG₂⟩ :=
    hLevi p F ψ ν n m π₁.representation π₀.representation hg₁ hg₀ ω₀ hω₀
  intro M₁ M₂ hM₁ hM₂ G₁ G₂ hG₁ hG₂
  have e₁ : G₁' = G₁ :=
    hG₁'.unique (isPadicSymmetricGammaFactor_of_isBlockPairGammaFactor hg₀ hg₁ hG₁)
  have e₂ : G₂' = G₂ :=
    hG₂'.unique (isPadicSymmetricGammaFactor_of_isBlockPairGammaFactor hg₁ hg₀ hG₂)
  subst e₁ e₂
  exact leviOppositeComposition_of_essentiallySquareIntegrable π₀ π₁ ν.val hν ψ hg₀ hg₁
    h₀.2.2 h₁.2.2 hω₀ hω₁ hC₁ hCG₁ hC₂ hCG₂ M₁ hM₁ M₂ hM₂

end Langlands.NormalizedIntertwining
