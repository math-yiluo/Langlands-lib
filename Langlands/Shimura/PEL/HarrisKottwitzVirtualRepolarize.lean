import Langlands.Shimura.PEL.HarrisKottwitzVirtualCorrection
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalPolarizationLawsStatement

/-! # Replacing the polarization of a reference -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
namespace VirtualReference

variable
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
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
    (Z : VirtualReference C P v r hAway γ) (b : VirtualChange (D := D) γ) (q : ℚˣ)
    (hp : Z.X.dualWitness.IsRationalPolarization P
      ((q : ℚ) • Z.X.changeForm (Z.ρ b.val.val)))

/-- Keep the twist, action, dual witness and multiplier and change only the polarization. -/
def repolarize : VirtualDatum C P v r where
  toVirtualTwist := Z.X.toVirtualTwist
  dimension := Z.X.dimension
  action := Z.X.action
  commute := Z.X.commute
  dualWitness := Z.X.dualWitness
  polarization := (q : ℚ) • Z.X.changeForm (Z.ρ b.val.val)
  isPolarization := hp
  rosati := by
    intro a
    have h := (Z.commutant (Z.ρ b.val.val)).mp ⟨_, rfl⟩
    unfold VirtualDatum.changeForm
    rw [map_smul, map_smul, LinearMap.smul_apply, ← comp0_assoc, h.2, comp0_assoc,
      Z.X.rosati, comp0_assoc]
  scalar := Z.X.scalar
  polarized := by
    have h := (Z.commutant (Z.ρ b.val.val)).mp ⟨_, rfl⟩
    rw [DualWitness.rationalPullback_smul, smul_comm (virtualMultiplier r Z.X.scalar : ℚ) (q : ℚ)]
    apply congrArg ((q : ℚ) • ·)
    have hπ := Z.X.polarized
    unfold DualWitness.rationalPullback at hπ
    unfold VirtualDatum.changeForm DualWitness.rationalPullback
    rw [← comp0_assoc, h.1, comp0_assoc, comp0_assoc, ← comp0_assoc Z.X.frobeniusIso.hom,
      hπ, map_smul]

theorem repolarize_form :
    (Z.repolarize b q hp).changeForm 1 = Z.X.changeForm ((q : ℚ) • Z.ρ b.val.val) := by
  change comp0 _ _ _ (id0 Z.X.abelian) ((q : ℚ) • Z.X.changeForm (Z.ρ b.val.val)) = _
  rw [id0_comp0]
  unfold VirtualDatum.changeForm
  rw [CategoryTheory.End.smul_asHom, map_smul, LinearMap.smul_apply]

open KottwitzLocal

private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

variable (U : FrobeniusExtension.{0} p r) (t : KottwitzTriple D p U.field.Carrier)
  (Z' : VirtualReference C P v r hAway t.rational) (b' : VirtualChange (D := D) t.rational)
  (hp' : Z'.X.dualWitness.IsRationalPolarization P
    ((q : ℚ) • Z'.X.changeForm (Z'.ρ b'.val.val)))

theorem changedBy_repolarize : Z'.ChangedBy U t b' (Z'.repolarize b' q hp') := by
  refine ⟨Iso.refl (Rationalization.of Z'.X.abelian), q⁻¹, ?_, ?_⟩
  · change Z'.X.Intertwines Z'.X (id0 Z'.X.abelian)
    simp only [VirtualDatum.Intertwines, comp0_id0, id0_comp0, forall_const, and_self]
  · change Z'.X.dualWitness.rationalPullback P Z'.X.dualWitness (id0 Z'.X.abelian)
      (Z'.X.changeForm (Z'.ρ b'.val.val)) = (↑q⁻¹ : ℚ) • ((q : ℚ) • _)
    rw [DualWitness.rationalPullback_id, smul_smul, Units.inv_mul, one_smul]

theorem realizes_repolarize (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (Δ : VirtualDieudonne p (LocalResidueClosure v.1))
    (ha : Z'.X.MatchesAway hAway compatibility t.away (fun _ => (q : ℚ) • Z'.ρ b'.val.val))
    (hp₀ : Z'.X.MatchesAtP U Δ t.delta ((q : ℚ) • Z'.ρ b'.val.val)) :
    (Z'.repolarize b' q hp').Realizes compatibility U t hAway Δ := by
  refine ⟨Z'.multiplier, ?_, ?_⟩
  · unfold VirtualDatum.MatchesAway
    dsimp only
    rw [repolarize_form]
    exact ha
  · unfold VirtualDatum.MatchesAtP
    rw [repolarize_form]
    exact hp₀

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
