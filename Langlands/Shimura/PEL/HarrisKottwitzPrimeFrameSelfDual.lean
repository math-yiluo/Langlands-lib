import Langlands.Shimura.PEL.HarrisKottwitzAssembleWeilFrame
import Langlands.Shimura.PEL.HarrisKottwitzPrimeFrameLattice
import Langlands.AbelianScheme.Tate.PrimeTwistNormalization

/-! # Self-duality of the prime lattice carried by a Weil frame -/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    (p : ℕ) [Fact p.Prime]

variable (P : Prerequisites.{u}) {S : Scheme.{u}} [QuasiSeparatedSpace S] {X : AbelianScheme S}
  (W : DualWitness X) (lam : Hom0 X (W.dual P))
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})
  (i : A →ₐ[ℚ] End0 X) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  (s : Spec (.of Ω) ⟶ S)

local notation "T" => Over.mk s
local notation "Frame" => PrimeWeilHom0Frame p P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
  W.evaluation compatibility T lam A i A (D.harrisHodgePELForm C)
local notation "primeForm" => primeRationalWeilAlongHom0BilinearMap P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  W.hasDual W.geometry W.inverseBundle W.evaluation compatibility T p

/-- Normalize the twist of the prime frame with a positive rational
rescaling of the homomorphism to the dual. -/
def primeFramePolarizationScale (frame : Frame) : ℚ :=
  TateTwist.primeTwistNormalization p (TateTwist.geometricPrimeTwistTrivialization p Ω)
    (Classical.choose frame.2)

omit [IsCMField K] [IsScalarTower ℚ K A] in
theorem primeFramePolarizationScale_pos (frame : Frame) :
    0 < primeFramePolarizationScale D C p P W lam compatibility i s frame :=
  TateTwist.primeTwistNormalization_pos p _ _

variable (Dat : HarrisKottwitzPrimeLocalDatum D C p)

omit [IsCMField K] in
/-- The prime lattice carried by the frame is self-dual for the scaled
Weil form with values tested in the actual integral Tate twist. -/
theorem primeFrameLattice_selfDual_scaled (frame : Frame) (y : Tate.PrimeAdic.Rational X T p) :
    (∀ x ∈ primeFrameLattice D C p Dat X T i frame.1,
      primeForm (primeFramePolarizationScale D C p P W lam compatibility i s frame • lam) x y ∈
        LinearMap.range (TateTwist.toRational Γ(Spec (.of Ω), ⊤) p)) ↔
      y ∈ primeFrameLattice D C p Dat X T i frame.1 := by
  let e := primeTateFrameLinearEquiv p X T A i A frame.1
  let t := Classical.choose frame.2
  have ht := Classical.choose_spec frame.2
  let q := primeFramePolarizationScale D C p P W lam compatibility i s frame
  let M := primeFrameLattice D C p Dat X T i frame.1
  let I := (algebraMap ℤ_[p] ℚ_[p]).range
  have hM : (M : Set (Tate.PrimeAdic.Rational X T p)) = (fun x => e x) ''
      (Dat.lattice : Set (ℚ_[p] ⊗[ℚ] A)) :=
    coe_primeFrameLattice D C p Dat X T i frame.1
  have hmem (x : ℚ_[p] ⊗[ℚ] A) : e x ∈ M ↔ x ∈ Dat.lattice := by
    change e x ∈ (M : Set (Tate.PrimeAdic.Rational X T p)) ↔ _
    rw [hM]
    constructor
    · rintro ⟨z, hz, he⟩
      rwa [e.injective he] at hz
    · intro hx
      exact ⟨x, hx, rfl⟩
  have htest (x z : ℚ_[p] ⊗[ℚ] A) :
      primeForm (q • lam) (e x) (e z) ∈ LinearMap.range (TateTwist.toRational Γ(Spec (.of Ω), ⊤) p) ↔
        D.harrisHodgePELFormBaseChange C ℚ_[p] x z ∈ I := by
    rw [primeRationalWeilAlongHom0BilinearMap_smul]
    change q • primeForm lam (frame.1 x) (frame.1 z) ∈ _ ↔ _
    rw [ht]
    exact TateTwist.primeTwistNormalization_mem_iff p
      (TateTwist.geometricPrimeTwistTrivialization p Ω) t _
  have hdual (z : ℚ_[p] ⊗[ℚ] A) :
      (∀ x ∈ Dat.lattice, D.harrisHodgePELFormBaseChange C ℚ_[p] x z ∈ I) ↔ z ∈ Dat.lattice := by
    rw [Dat.lattice_selfDual z]
    refine forall_congr' (fun x => forall_congr' (fun _ => ?_))
    rw [← (D.harrisHodgePELFormBaseChange_isAlt C ℚ_[p]).neg_eq z x]
    exact I.neg_mem_iff
  obtain ⟨z, rfl⟩ := e.surjective y
  constructor
  · intro hy
    apply (hmem z).mpr
    apply (hdual z).mp
    intro x hx
    exact (htest x z).mp (hy (e x) ((hmem x).mpr hx))
  · intro hz x hx
    have hx' : x ∈ (M : Set (Tate.PrimeAdic.Rational X T p)) := hx
    rw [hM] at hx'
    obtain ⟨a, ha, rfl⟩ := hx'
    exact (htest a z).mpr ((hdual z).mpr ((hmem z).mp hz) a ha)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
