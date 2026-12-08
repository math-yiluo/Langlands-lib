import Langlands.AbelianScheme.ConnectedIsogenyRationalIso
import Langlands.AbelianScheme.PolarizedFiniteLevel.PrimeToPPolarizationScale
import Langlands.AbelianScheme.Tate.PrimePerfectWeilReflection
import Langlands.Shimura.PEL.HarrisKottwitzPrimeFrameSelfDual

/-! # A prime-to-`p` polarization from a prime frame -/

open CategoryTheory AlgebraicGeometry

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale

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
    (p : ℕ) [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)

variable (P : Prerequisites.{u}) {S : Scheme.{u}} [QuasiSeparatedSpace S] [IsLocallyNoetherian S]
  [ConnectedSpace S] {X : AbelianScheme S} (W : DualWitness X) (mu : X ⟶ W.dual P)
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})
  (htor : TorsionFiniteEtaleStatement.{u})
  (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
  (i : A →ₐ[ℚ] End0 X) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  (s : Spec (.of Ω) ⟶ S)

local notation "T" => Over.mk s
local notation "DX" => W.dual P
local notation "Frame" => PrimeWeilHom0Frame p P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
  W.evaluation compatibility T (homToHom0 mu) A i A (D.harrisHodgePELForm C)
local notation "scale" frame => primeFramePolarizationScale D C p P W (homToHom0 mu)
  compatibility i s frame
local notation "primeImage" => GroupScheme.Tate.PrimeAdic.integralImage X.toGrp T p
local notation "primeForm" => primeRationalWeilAlongHom0BilinearMap P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  W.hasDual W.geometry W.inverseBundle W.evaluation compatibility T p

/-- If the prime frame carries the reference lattice onto the actual Tate
lattice, its normalized polarization is prime-to-`p`. -/
def primeFramePrimeToPPolarization (hmu : W.IsPolarization P mu) (frame : Frame)
    (himage : primeFrameLattice D C p Dat X T i frame.1 = primeImage) :
    { lam : HomP p X DX // W.IsPrimeToPPolarization P p lam ∧
      homPToHom0 p X DX lam = (scale frame) • homToHom0 mu } := by
  let q := scale frame
  have hq : 0 < q :=
    primeFramePolarizationScale_pos D C p P W (homToHom0 mu) compatibility i s frame
  let e₀ := hmu.1.rationalIso mu
  let e : Rationalization.of X ≅ Rationalization.of DX :=
    ⟨q • e₀.hom, q⁻¹ • e₀.inv, by
      change comp0 X DX X (q • e₀.hom) (q⁻¹ • e₀.inv) = id0 X
      have h : comp0 X DX X e₀.hom e₀.inv = id0 X := e₀.hom_inv_id
      simp only [map_smul, LinearMap.smul_apply, smul_smul, h, inv_mul_cancel₀ hq.ne', one_smul], by
      change comp0 DX X DX (q⁻¹ • e₀.inv) (q • e₀.hom) = id0 DX
      have h : comp0 DX X DX e₀.inv e₀.hom = id0 DX := e₀.inv_hom_id
      simp only [map_smul, LinearMap.smul_apply, smul_smul, h, mul_inv_cancel₀ hq.ne', one_smul]⟩
  refine W.primeToPPolarizationOfPositiveSmul P hu p htor s
    (W.primeToPIsoOfSelfDualWeil P compatibility p htor hu s e ?_) hmu hq ?_
  · intro y
    change (∀ x : Tate.PrimeAdic.Integral X T p,
      primeForm (q • homToHom0 mu) (Tate.PrimeAdic.toRational X T p x) y ∈
        LinearMap.range (TateTwist.toRational Γ(Spec (.of Ω), ⊤) p)) ↔ y ∈ primeImage
    have h := primeFrameLattice_selfDual_scaled D C p P W (homToHom0 mu) compatibility
      i s Dat frame y
    rw [himage] at h
    constructor
    · intro hy
      apply h.mp
      rintro _ ⟨x, rfl⟩
      exact hy x
    · intro hy x
      exact h.mpr hy _ ⟨x, rfl⟩
  · rw [W.homPToHom0_primeToPIsoOfSelfDualWeil_hom]
    rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
