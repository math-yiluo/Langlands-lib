import Langlands.Shimura.PEL.HarrisKottwitzCrystalConjugation

/-! # Changing the period index of a crystalline realization -/
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open scoped TensorProduct

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open KottwitzLocal
private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

open VirtualDatum IsLocalRing
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 300000

/-- Express the same extension at an equal period, retaining its field and maps. -/
def periodExtension {p r s : ℕ} [Fact p.Prime] (U : FrobeniusExtension.{0} p r) (h : r = s) :
    FrobeniusExtension.{0} p s :=
  ⟨U.field, U.localData, U.unramified, U.embedding, U.frobenius, h ▸ U.cyclic, U.arithmetic⟩

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
  [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀)}
  {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove K (rationalPrimePlace p))
  {P : Prerequisites.{0}}
variable {D}
    {k : Type} [Field k] {B : AbelianScheme (Spec (CommRingCat.of k))}
    {Y : DualWitness B} {Δ : VirtualDieudonne p k}
    {α : A →ₐ[ℚ] End0 B} {π : End0 B} {μ : Hom0 B (Y.dual P)}
    {r s : ℕ} {Z : FrobeniusExtension.{0} p r}
    {δ : D.rationalInvolution.Points Z.field.Carrier}

omit [IsCMField K] [Module.Finite ℚ A] [IsScalarTower ℚ K A] in
theorem VirtualDatum.IsVirtualFrame.atPeriod (h : r = s)
    (q : IsVirtualFrame (C := C) Z B Y Δ δ α π μ) :
    IsVirtualFrame (C := C) (periodExtension Z h) B Y Δ δ α π μ := by
  subst s
  exact q

omit [IsCMField K] [Module.Finite ℚ A] [IsScalarTower ℚ K A] in
theorem matchesAtP_of_frame (X : VirtualDatum C P v s) (h : r = s)
    (Ξ : VirtualDieudonne p (LocalResidueClosure v.1)) (π₀ : End0 X.abelian)
    (hp : X.frobenius = π₀) {δ' : D.rationalInvolution.Points Z.field.Carrier}
    (hd : Langlands.TraceFormula.IsTwistedConjugate ⊤
      (D.rationalInvolution.pointsMap (Z.frobenius.restrictScalars ℚ).toAlgHom) δ δ')
    (q : IsVirtualFrame (C := C) Z X.abelian X.dualWitness Ξ δ' X.action π₀ X.polarization) :
    X.MatchesAtP (periodExtension Z h) Ξ δ 1 := by
  unfold MatchesAtP
  rw [changeForm_one, hp]
  exact (q.of_twistedConjugate hd).atPeriod h

end Langlands.Shimura.PEL.KottwitzPointCount
