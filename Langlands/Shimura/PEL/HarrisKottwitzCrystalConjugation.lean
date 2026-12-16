import Langlands.Shimura.PEL.HarrisKottwitzMarkingFrames
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHodgeLaw

/-! # Twisted conjugacy and the crystalline frame -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

variable {E K A : Type}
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

open AlgebraInvolution hiding map_mul
open Langlands.TraceFormula

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {U : FrobeniusExtension.{0} p r}
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "R" => D.rationalInvolution
local notation "τ" => (U.frobenius.restrictScalars ℚ).toAlgHom
local notation "θ" => (R).pointsMap τ

namespace VirtualDatum

variable {δ δ' : D.rationalInvolution.Points U.field.Carrier}

omit [IsScalarTower E K A] in
theorem virtualPhi_right (g : (R).Points J) (hg : g⁻¹ * δ * (θ) g = δ') :
    Function.Semiconj (fun x : V => x * g.val.1.val) (virtualPhi U δ) (virtualPhi U δ') := by
  intro x
  have h : δ⁻¹ * g = (θ) g * δ'⁻¹ := by rw [← hg]; group
  have hu := congrArg (fun a : (R).Points J => a.val.1.val) h
  change (δ⁻¹).val.1.val * g.val.1.val =
    changeCoefficients τ g.val.1.val * (δ'⁻¹).val.1.val at hu
  simp only [virtualPhi, map_mul, mul_assoc, hu]

variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {B : AbelianScheme (Spec (CommRingCat.of k))} {Y : DualWitness B}
    {Δ : VirtualDieudonne p k} {α : A →ₐ[ℚ] End0 B} {π : End0 B} {μ : Hom0 B (Y.dual P)}

/-- Transport along a twisted conjugator by right multiplication on the source. -/
def CrystalFrame.conjugate (q : CrystalFrame (C := C) U B Y Δ δ' α π μ)
    (g : (R).Points J) (hg : g⁻¹ * δ * (θ) g = δ') :
    CrystalFrame (C := C) U B Y Δ δ α π μ := by
  let m := g.val.1.mulRightLinearEquiv J
  let η := q.η.comp m.toLinearMap.toAddMonoidHom
  let ν := Points.multiplier (R) J g
  have hs : Function.Semiconj m (virtualPhi U δ) (virtualPhi U δ') := virtualPhi_right g hg
  refine ⟨q.i, q.ι, η, q.scale * Units.map q.ι ν, q.weilDual, q.scalars, q.sigma,
    q.fixed, q.inj.comp m.injective, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Submodule.span _ (Set.range (q.η ∘ m)) = ⊤
    rw [Set.range_comp, m.surjective.range_eq, Set.image_univ, q.span]
  · intro a x
    change q.η (m (a • x)) = _
    rw [map_smul, q.smul]
    rfl
  · intro a x z
    change q.η (((1 ⊗ₜ[ℚ] a) * x) * g.val.1.val) z = _
    rw [mul_assoc, q.action]
    rfl
  · intro x z
    change q.η (m (virtualPhi U δ x)) _ = _
    rw [hs x, q.phi]
    rfl
  · intro x z
    change q.η (m ((virtualPhi U δ)^[r] x)) _ = _
    rw [hs.iterate_right r x, q.descent]
    rfl
  · intro x y
    change q.η (x * g.val.1.val) (frameOperator (Δ := Δ) q.i μ (q.η (y * g.val.1.val))) =
      q.scale.val * q.ι ν.val * _
    rw [q.pairing, KottwitzTriple.hodge_similitude C U, map_mul, mul_assoc]

omit [CharP k p] [PerfectRing k p] in
theorem IsVirtualFrame.of_twistedConjugate
    (q : IsVirtualFrame (C := C) U B Y Δ δ' α π μ)
    (h : IsTwistedConjugate ⊤ (θ) δ δ') : IsVirtualFrame (C := C) U B Y Δ δ α π μ := by
  let := Δ.charP
  let := Δ.perfect
  obtain ⟨g, _, hg⟩ := h
  obtain ⟨e⟩ := q.comparison
  exact (e.conjugate g hg).matches

end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
