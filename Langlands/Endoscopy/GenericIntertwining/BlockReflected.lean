import Langlands.Endoscopy.GenericIntertwining.BlockSignedCoefficient
import Langlands.Representation.NormalizedIntertwining.UnitaryPairFactorConjugationProof
import Langlands.Representation.NormalizedIntertwining.NormalizingFactorConjugation

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
open scoped ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining.BlockLine
open GeneralLinear NormalizedIntertwining HarmonicAnalysis BlockModels Whittaker MeasureTheory
open RankinSelberg _root_.Polynomial
universe u v

private theorem gamma_conj (q : ℕ) (e e' : ℂˣ × ℤ) (L D L' D' : ℂ[X]) (a s : ℂ)
    (hL : L' = L.map (starRingEnd ℂ)) (hD : D' = D.map (starRingEnd ℂ))
    (he : e'.2 = e.2 ∧ (e'.1 : ℂ) = a * conj (e.1 : ℂ)) :
    polynomialGammaExpression q e'.1 e'.2 L' D' (conj s) =
      a * conj (polynomialGammaExpression q e.1 e.2 L D s) := by
  have h : 1 - conj s = conj (1 - s) := by rw [map_sub, map_one]
  unfold polynomialGammaExpression epsilonMonomial
  rw [h, he.1, he.2, hL, hD, spectralPoint_conj, spectralPoint_conj,
    NormalizedIntertwining.eval_map_conj, NormalizedIntertwining.eval_map_conj,
    map_div₀, map_mul, map_mul, map_zpow₀, map_inv₀, map_inv₀]
  ring

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
local instance reflectedFieldMeasurable : MeasurableSpace F.Carrier := borel _
local instance reflectedFieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
local instance reflectedGroupMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance reflectedGroupBorel (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
local instance reflectedCountable : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}

local notation "P₀" => standard F B
local notation "Q₀" => blockTarget F B w
local notation "A₀" => permutedShape B w
local notation "E₀" => standard F A₀
local notation "π'" => permutedBlocks w π
local notation "τ" => leviAction F B π
local notation "τ'" => leviAction F A₀ π'
local notation "U₀" => upperUnipotent N F.Carrier
local notation "χ₀" => entrywiseCharacter ψ.complex N
local notation "sp" s => permutedParameter w s
local notation "ref" s => (fun i => -conj (s i))

namespace Operators
variable (X : Operators.{u,v} ν w π)
    (Y : Operators.{u,v} (B := permutedShape B w) ν w⁻¹ (permutedBlocks w π))

private theorem gamma_factor
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ (T₀).IsTempered (π i).representation)
    (c : Fin B.length → ℂ) (hc : ∀ i v, (π i).representation (-1) v = c i • v)
    (s : Fin B.length → ℂ) (a : Fin B.length × Fin B.length)
    (ha : a ∈ permutationInversions B.length w) :
    let z := c a.1 ^ B.size a.2 * c a.2 ^ B.size a.1
    z ≠ 0 ∧ pairGamma F Y.L Y.D Y.e (sp (ref s)) (w a.2, w a.1) =
      z * conj (pairGamma F X.L X.D X.e s a) := by
  intro z
  have hinv : ∀ i, w⁻¹ (w i) = i := fun i => by simp
  have hb : (w a.2, w a.1) ∈ permutationInversions (A₀).length w⁻¹ := by
    obtain ⟨h, k⟩ := (mem_permutationInversions_iff _ _ _).mp ha
    refine (mem_permutationInversions_iff _ _ _).mpr ⟨k, ?_⟩
    exact lt_of_eq_of_lt (hinv a.1) (lt_of_lt_of_eq h (hinv a.2).symm)
  have hu (i : Fin B.length) : (π i).representation.IsIrreducible ∧ (π i).IsAdmissible ∧
      IsUnitarizable (π i).representation :=
    ⟨(hπ i).1, (hπ i).2.isAdmissible, glTemperedUnitarity.{u,max u v} p F T₀ (B.size i)
      (B.positive i) (π i) (π i).representation (hπ i).1 (hπ i).2⟩
  have main (i j : Fin B.length) (hi : i = a.1) (hj : j = a.2) :
      IsBlockPairLPolynomial.{u,v} F ψ ν (π i) (contragredientBlock π j) (X.L a.1 a.2) ∧
      IsBlockPairEpsilonFactor.{u,v} F ψ ν (π i) (contragredientBlock π j) (X.e a.1 a.2) ∧
      IsBlockPairLPolynomial.{u,v} F ψ ν (π j) (contragredientBlock π i) (X.D a.1 a.2) := by
    subst i j
    exact ⟨(X.presentation.factors a ha).1, (X.presentation.factors a ha).2,
      PairTable.swap (X.dual a ha)⟩
  obtain ⟨hL, he, hD⟩ := main _ _ (hinv _) (hinv _)
  obtain ⟨hL', he'⟩ := Y.presentation.factors _ hb
  have hD' := PairTable.swap (Y.dual _ hb)
  have hf := unitaryPairFactorConjugationProof.{u,v} p F ψ ν _ _
    (π (w⁻¹ (w a.1))) (π (w⁻¹ (w a.2))) (hu _) (hu _)
  have hd := unitaryPairFactorConjugationProof.{u,v} p F ψ ν _ _
    (π (w⁻¹ (w a.2))) (π (w⁻¹ (w a.1))) (hu _) (hu _)
  have hl := hf.1 _ _ hL hL'
  have hd' := hd.1 _ _ hD hD'
  have heq := hf.2 _ _ (hc _) (hc _) _ _ he he'
  simp only [hinv] at heq
  refine ⟨?_, ?_⟩
  · intro h
    have hn := (Y.e (w a.2) (w a.1)).1.ne_zero
    apply hn
    exact heq.2.trans (by rw [show c a.1 ^ B.size a.2 * c a.2 ^ B.size a.1 = 0 from h, zero_mul])
  · simp only [pairGamma, permutedParameter, hinv, neg_sub_neg, ← map_sub]
    exact gamma_conj _ _ _ _ _ _ _ z _ hl hd' heq

theorem gamma_reflected
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ (T₀).IsTempered (π i).representation)
    (c : Fin B.length → ℂ) (hc : ∀ i v, (π i).representation (-1) v = c i • v)
    (s : Fin B.length → ℂ) :
    returnSign B w c ≠ 0 ∧
      Y.gammaProduct (sp (ref s)) = returnSign B w c * conj (X.gammaProduct s) := by
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun a ha => (X.gamma_factor Y hπ c hc s a ha).1), ?_⟩
  unfold gammaProduct returnSign
  rw [prod_permutationInversions_inv, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a ha => (X.gamma_factor Y hπ c hc s a ha).2

variable {ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)}
    {Ω : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
      ((standard F B).ind (leviAction F B π s))}
    {Ω' : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
      ((standard F (permutedShape B w)).ind (leviAction F (permutedShape B w) (permutedBlocks w π) s))}

/-- Evaluation after the common-Levi target is put in the permuted standard model. -/
def targetJacquet (π : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (w : Equiv.Perm (Fin B.length))
    (Λ : ∀ s, functionals U₀ χ₀ ((standard F (permutedShape B w)).ind
      (leviAction F (permutedShape B w) (permutedBlocks w π) s)))
    (s : Fin B.length → ℂ) :
    functionals U₀ χ₀ ((blockTarget F B w).toParabolic.ind (leviAction F B π s)) :=
  functionalsComap (toPermuted π w s) (Λ (permutedParameter w s))

theorem reflected_coefficient
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ (T₀).IsTempered (π i).representation)
    (hn : ω ≠ 0)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor T₀ B π 0).representation)
    (hΩ : JacquetFamily F B π ψ ν.val.measure ω Ω)
    (hΩ' : JacquetFamily F A₀ π' ψ ν.val.measure (permutedDual π w ω) Ω') :
    ∃ b : ℝ, ∀ s, Chamber w b s → ∀ g : (Q₀).toParabolic.sections (τ (ref s)),
      conj (X.gammaProduct s) * (Ω (ref s)).val (opposite π w Y (ref s) g) =
        (targetJacquet (ψ := ψ) π w Ω' (ref s)).val g := by
  choose c hc _ using fun i => exists_centralSign (T := T₀) (π i)
    ⟨(hπ i).1, (hπ i).2.isAdmissible⟩
    (glTemperedUnitarity.{u,max u v} p F T₀ (B.size i) (B.positive i) (π i)
      (π i).representation (hπ i).1 (hπ i).2)
  obtain ⟨b, hb⟩ := Y.gamma_opposite (Ω := Ω) (Ω' := Ω') (ω := ω) hπ hn hω hΩ hΩ' c hc
  refine ⟨b, fun s hs g => ?_⟩
  have hh := hb (ref s) hs.reflected g
  obtain ⟨hne, he⟩ := X.gamma_reflected Y hπ c hc s
  rw [he, mul_assoc] at hh
  exact mul_left_cancel₀ hne hh

end Operators
end Langlands.Endoscopy.GenericIntertwining.BlockLine
