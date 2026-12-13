import Langlands.Shimura.PEL.HarrisKottwitzVirtualChangePolarization
import Langlands.Shimura.PEL.HarrisKottwitzVirtualChangeSquaresProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalPolarizationLawsProof

/-! # Changing a rational polarization by a sum of squares -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open Langlands.CentralSimple

private theorem polarization_of_squares {k : Type} [Field k] [IsAlgClosed k]
    (P : Prerequisites.{0}) {X : AbelianScheme (Spec (CommRingCat.of k))}
    (W : DualWitness X) (f : Hom0 X (W.dual P)) (hf : W.IsRationalPolarization P f)
    {H : Type} [Field H] (ρ : H →+* End0 X)
    (adj : ∀ a, comp0 _ _ _ (ρ a).asHom f = comp0 _ _ _ f (W.rationalMap P W (ρ a).asHom))
    (x : H) (hs : IsSumSq x) (hx : x ≠ 0) :
    W.IsRationalPolarization P (comp0 _ _ _ (ρ x).asHom f) := by
  induction hs with
  | zero => exact (hx rfl).elim
  | @sq_add a s _ ih =>
    by_cases ha : a = 0
    · rw [ha, zero_mul, zero_add] at hx ⊢
      exact ih hx
    have hp : W.IsRationalPolarization P (comp0 _ _ _ (ρ (a * a)).asHom f) := by
      let u := Units.map ρ.toMonoidHom (Units.mk0 a ha)
      let e := (CategoryTheory.Aut.unitsEndEquivAut (Rationalization.of X) u).asIso
      have he := (rationalPolarizationLaws P k X W f hf).2 e
      change W.IsRationalPolarization P (comp0 _ _ _ (comp0 _ _ _ (ρ a).asHom f)
        (W.rationalMap P W (ρ a).asHom)) at he
      rw [map_mul]
      change W.IsRationalPolarization P (comp0 _ _ _
        (comp0 _ _ _ (ρ a).asHom (ρ a).asHom) f)
      rw [comp0_assoc, adj, ← comp0_assoc]
      exact he
    by_cases h : s = 0
    · rw [h, add_zero]
      exact hp
    rw [map_add]
    change W.IsRationalPolarization P (comp0 _ _ _ ((ρ (a * a)).asHom + (ρ s).asHom) f)
    rw [map_add, LinearMap.add_apply]
    exact (rationalPolarizationLaws P k X W _ hp).1 _ (ih h)

variable
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {γ : D.rationalInvolution.similitudes}
    (Z : VirtualReference C P v r hAway γ)

local notation "S" => D.similitudeSubfield γ

theorem harrisKottwitzVirtualChangePolarization :
    HarrisKottwitzVirtualChangePolarizationStatement Z := by
  intro hD hreg b he
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let H := D.similitudeSubfieldFixed γ hD
  obtain ⟨x, hx, hs⟩ := harrisKottwitzVirtualChangeSquares D γ hD hreg b he
  have hn : x ≠ 0 := by
    intro h
    have hz : x.val = 0 := congrArg Subtype.val h
    rcases hx with h' | h'
    · exact b.val.ne_zero (h'.symm.trans hz)
    · exact (neg_ne_zero.mpr b.val.ne_zero) (h'.symm.trans hz)
  let ρ := Z.ρ.comp (algebraMap H S)
  have adj (a : H) := Z.adjoint a.val a.val (congrArg Subtype.val
    ((mem_unitaryEmbeddingFixedField (D.similitudeSubfieldInvolution γ hD) _).mp a.property))
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed (LocalResidueClosure v.1) :=
    IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
  have hp : Z.X.dualWitness.IsRationalPolarization P (Z.X.changeForm (Z.ρ x.val)) :=
    polarization_of_squares (k := LocalResidueClosure v.1) P Z.X.dualWitness Z.X.polarization
      Z.X.isPolarization ρ adj x hs hn
  rcases hx with hx | hx
  · refine ⟨1, ?_⟩
    rw [Units.val_one, one_smul, ← hx]
    exact hp
  · refine ⟨-1, ?_⟩
    rw [hx, map_neg] at hp
    change Z.X.dualWitness.IsRationalPolarization P
      (comp0 _ _ _ (-(Z.ρ b.val.val).asHom) Z.X.polarization) at hp
    rw [map_neg, LinearMap.neg_apply] at hp
    change Z.X.dualWitness.IsRationalPolarization P ((-1 : ℚ) • _)
    rw [neg_one_smul]
    exact hp

end Langlands.Shimura.PEL.KottwitzPointCount
