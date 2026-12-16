import Langlands.Shimura.PEL.HarrisKottwitzMarkingFrames
import Langlands.Shimura.PEL.HarrisKottwitzPeriodShift
import Langlands.Shimura.PEL.HarrisKottwitzPeriodIntegers
import Langlands.Shimura.PEL.HarrisKottwitzTraitReduction
import Langlands.Shimura.Unitary.PointsSplit

/-! # Matching a twisted conjugator to the residue embedding -/
/-! # Frobenius shifts of reduced reference coordinates -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

variable {E K A : Type}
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

open scoped TensorProduct KottwitzLocal
open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
variable
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    {θ : ℂ →+* PadicAlgCl p} {j : ℕ}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)

private local instance (X : PadicField.{0} p) : CharZero X.Carrier :=
  Algebra.charZero_of_charZero (Padic p) X.Carrier

open CrystalPeriod
local notation "σ" => D.rationalInvolution
local notation "κ" => LocalResidueClosure v.1
variable (hv : v = harrisPlace p θ C.distinguishedEmbedding)

/-- Inverse to the step `y ↦ δ * T.twist y` on conjugators. -/
def markingBack (δ y : T.ExtensionPoints) : T.ExtensionPoints :=
  (σ).pointsMap (T.extension.frobenius.symm.toAlgHom.restrictScalars ℚ) (δ⁻¹ * y)

omit [IsScalarTower E K A] in
theorem markingBack_step (δ y : T.ExtensionPoints) :
    δ * T.twist (markingBack c T δ y) = y := by
  unfold markingBack TestDatum.twist
  rw [← MonoidHom.comp_apply, ← AlgebraInvolution.pointsMap_comp]
  have e : (T.extension.frobenius.toAlgHom.restrictScalars ℚ).comp
      (T.extension.frobenius.symm.toAlgHom.restrictScalars ℚ) =
      AlgHom.id ℚ T.extension.field.Carrier := by
    ext x
    exact T.extension.frobenius.apply_symm_apply x
  rw [e, AlgebraInvolution.pointsMap_id]
  exact mul_inv_cancel_left δ y

open VirtualDatum
local notation "Fp" => T.extension.field.Carrier
local notation "W" => WittVector p κ
local notation "QW" => FractionRing W

/-- The shift from the residue embedding on the chosen local coefficient field
into the one induced by the frame's Witt embedding. -/
def markingShift (Z₀ : VirtualDatum C P v r) (Δ : VirtualDieudonne p κ) {δ : T.ExtensionPoints}
    (e : CrystalComparison T.extension Z₀ Δ δ) : ℕ :=
  letI := Δ.charP
  letI := Δ.perfect
  letI := e.ι.toAlgebra
  (exists_periodShift T.extension (exists_traitReduction v θ C.distinguishedEmbedding hv).choose
    (periodInteger_iff T.extension e.ι e.scalars)).choose

theorem markingShift_spec (Z₀ : VirtualDatum C P v r) (Δ : VirtualDieudonne p κ)
    {δ : T.ExtensionPoints} (e : CrystalComparison T.extension Z₀ Δ δ) :
    letI := Δ.charP
    letI := Δ.perfect
    letI := e.ι.toAlgebra
    ∀ x : virtualIntegers T.extension,
      geometricPeriodReduction T.extension (exists_traitReduction v θ C.distinguishedEmbedding hv).choose
        ((integerFrob T.extension)^[markingShift c T hv Z₀ Δ e] x) =
      periodReduction (periodInteger_iff T.extension e.ι e.scalars) x := by
  let := Δ.charP
  let := Δ.perfect
  let := e.ι.toAlgebra
  exact (exists_periodShift T.extension (exists_traitReduction v θ C.distinguishedEmbedding hv).choose
    (periodInteger_iff T.extension e.ι e.scalars)).choose_spec

omit [IsScalarTower E K A] in
/-- Applying Frobenius after the backward step recovers the original twisted entry. -/
theorem twist_markingBack (δ y : T.ExtensionPoints) :
    let z := markingBack c T δ y
    T.twist (z⁻¹ * δ * T.twist z) = y⁻¹ * δ * T.twist y := by
  let z := markingBack c T δ y
  have h : δ * T.twist z = y := markingBack_step c T δ y
  change T.twist (z⁻¹ * δ * T.twist z) = _
  rw [mul_assoc, h, map_mul, map_inv]
  congr 1
  rw [← h, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

omit [IsScalarTower E K A] in
theorem twist_iterate_markingBack (δ y : T.ExtensionPoints) (s : ℕ) :
    let z := (markingBack c T δ)^[s] y
    (T.twist)^[s] (z⁻¹ * δ * T.twist z) = y⁻¹ * δ * T.twist y := by
  induction s with
  | zero => rfl
  | succ s ih =>
    dsimp only
    rw [Function.iterate_succ_apply' (markingBack c T δ), Function.iterate_succ_apply T.twist,
      twist_markingBack]
    exact ih

omit [IsScalarTower E K A] in
theorem markingBack_of_step (δ y : T.ExtensionPoints) :
    markingBack c T δ (δ * T.twist y) = y := by
  unfold markingBack TestDatum.twist
  rw [inv_mul_cancel_left, ← MonoidHom.comp_apply, ← AlgebraInvolution.pointsMap_comp]
  have e : (T.extension.frobenius.symm.toAlgHom.restrictScalars ℚ).comp
      (T.extension.frobenius.toAlgHom.restrictScalars ℚ) =
      AlgHom.id ℚ T.extension.field.Carrier := by
    ext x
    exact T.extension.frobenius.symm_apply_apply x
  rw [e, AlgebraInvolution.pointsMap_id]
  rfl

omit [IsScalarTower E K A] in
/-- The backward shift preserves the left action of the twisted centralizer.
On the right it undoes the corresponding iterate of scalar Frobenius. -/
theorem markingBack_equivariant (δ g y k : T.ExtensionPoints)
    (hg : g * δ = δ * T.twist g) (s : ℕ) :
    (markingBack c T δ)^[s] (g * y * (T.twist)^[s] k) =
      g * (markingBack c T δ)^[s] y * k := by
  induction s generalizing y with
  | zero => rfl
  | succ s ih =>
    have h : g * y * (T.twist)^[s+1] k =
        δ * T.twist (g * markingBack c T δ y * (T.twist)^[s] k) := by
      rw [Function.iterate_succ_apply' T.twist, map_mul, map_mul, ← mul_assoc, ← mul_assoc,
        ← hg, mul_assoc g δ, markingBack_step]
    rw [Function.iterate_succ_apply, h, markingBack_of_step, ih, Function.iterate_succ_apply]

end Langlands.Shimura.PEL.KottwitzPointCount
