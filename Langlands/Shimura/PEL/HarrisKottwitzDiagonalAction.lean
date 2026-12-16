import Langlands.Shimura.PEL.HarrisKottwitzDiagonalCoordinates
import Langlands.Shimura.PEL.HarrisKottwitzMarkingFrames
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPAction
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateLatticeProof

/-! # Rational centralizer action in Tate and crystalline coordinates -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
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

variable {h : RationalProfiniteIntegerAdeleComparison}
  (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})

local notation "Af" => PrimeToFiniteAdeles p
local notation "κ" => LocalResidueClosure v.1
local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "R" => D.rationalInvolution

open private commute_tensorScalar from Langlands.Shimura.PEL.HarrisKottwitzRegularNormCentralizer
open VirtualDatum KottwitzGlobal
variable {hAway compatibility} {γ : D.rationalInvolution.similitudes}
    (Z : VirtualReference C P v r hAway γ) {Y : VirtualDatum C P v r}
    (f : Rationalization.of Y.abelian ≅ Rationalization.of Z.X.abelian)
    (hf : Y.Intertwines Z.X f.hom)
local notation "S" => D.similitudeSubfield γ
local notation "a₀" => ((R).underlyingUnit γ : A)

namespace VirtualReference

/-- Transport the full field action along a rational identification. -/
def fieldAction : S →+* End0 Y.abelian where
  toFun x := CategoryTheory.End.of ((f.hom ≫ (Z.ρ x).asHom) ≫ f.inv)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [CategoryTheory.End.mul_asHom]
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [Preadditive.comp_add, Preadditive.add_comp]

private theorem fieldAction_eq (x : S) (y : End0 Y.abelian)
    (hy : comp0 _ _ _ y.asHom f.hom = comp0 _ _ _ f.hom (Z.ρ x).asHom) :
    Z.fieldAction (Y := Y) f x = y := by
  apply CategoryTheory.End.ext
  change (f.hom ≫ (Z.ρ x).asHom) ≫ f.inv = y.asHom
  change y.asHom ≫ f.hom = f.hom ≫ (Z.ρ x).asHom at hy
  rw [← hy, Category.assoc, f.hom_inv_id, Category.comp_id]

include hf in
theorem fieldAction_generator :
    Z.fieldAction (Y := Y) f ⟨a₀, Algebra.self_mem_adjoin_singleton _ _⟩ = Y.frobenius := by
  apply Z.fieldAction_eq f
  rw [Z.generator]
  exact hf.1

include hf in
theorem fieldAction_centre (k : K) : Z.fieldAction (Y := Y) f (algebraMap K S k) =
    Y.action (algebraMap K A k) := by
  apply Z.fieldAction_eq f
  rw [Z.centre]
  exact hf.2 _

variable (hD : D.IsDivision) (hreg : IsRegularRational D γ)
local notation "τ" => (R).similitudeCentralizerInvolution γ

theorem centralizerAut_hom (a : (τ).similitudes) :
    (Z.centralizerAut hD hreg (Y := Y) f a).hom =
      (Z.fieldAction (Y := Y) f (centralizerUnit hD hreg a).val).asHom := rfl

end VirtualReference

variable (hD : D.IsDivision) {u : D.similitudeSubfield γ}
local notation "ρ" => Z.fieldAction (Y := Y) f
local notation "act" => Tate.rationalHomMap pt (fun m => m.Coprime p)

include hf hD in
theorem FrobeniusEvaluation.tate {δ : (R).PrimeToPoints p}
    (q : Y.AwayComparison hAway compatibility δ) {z : Af ⊗[ℚ] A}
    (hz : FrobeniusEvaluation D γ δ.val.1.val u z) :
    ∀ x, act ((ρ) u).asHom (q.η x) = q.η (x * z) := by
  let := D.similitudeSubfieldField γ hD
  let α := Tate.rationalEndAction Y.abelian pt (fun m => m.Coprime p)
  change ∀ x, α ((ρ) u) (q.η x) = q.η (x * z)
  induction hz with
  | generator => rw [Z.fieldAction_generator f hf]; exact q.frobenius
  | scalar k =>
    rw [Z.fieldAction_centre f hf]
    intro x
    rw [(commute_tensorScalar k x).eq]
    exact q.action _ _
  | add h₁ h₂ ih₁ ih₂ =>
    intro x
    rw [map_add, map_add, LinearMap.add_apply, ih₁, ih₂, mul_add, map_add]
  | @mul u v a b h₁ h₂ ih₁ ih₂ =>
    intro x
    rw [mul_comm u v, map_mul, map_mul, Module.End.mul_apply, ih₁, ih₂, mul_assoc]

include hf in
theorem VirtualReference.centralizerAut_inv_tate (hreg : IsRegularRational D γ)
    (a : ((R).similitudeCentralizerInvolution γ).similitudes)
    {δ : (R).PrimeToPoints p} (q : Y.AwayComparison hAway compatibility δ)
    (g : (R).PrimeToPoints p)
    (hg : FrobeniusEvaluation D γ δ.val.1.val (centralizerUnit hD hreg a).val g.val.1.val) :
    ∀ x, act (Z.centralizerAut hD hreg (Y := Y) f a).inv x =
      q.η (q.η.symm x * (g⁻¹).val.1.val) := by
  intro x
  let e := Z.centralizerAut hD hreg (Y := Y) f a
  let y := q.η.symm x * (g⁻¹).val.1.val
  have hy : act e.hom (q.η y) = x := by
    rw [centralizerAut_hom, hg.tate Z f hf hD q]
    change q.η (q.η.symm x * g.val.1.inv * g.val.1.val) = x
    rw [mul_assoc, g.val.1.inv_val, mul_one, q.η.apply_symm_apply]
  have hi : Rationalization.comp _ _ _ e.hom e.inv = Rationalization.identity Y.abelian :=
    e.hom_inv_id
  have h := congrArg (fun d => act d (q.η y)) hi
  dsimp only at h
  rw [Tate.rationalHomMap_comp, LinearMap.comp_apply, hy, Tate.rationalHomMap_identity] at h
  exact h

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable [IsScalarTower ℚ K A] {d : ℕ} (U : FrobeniusExtension.{0} p d)
    (t : KottwitzTriple D p U.field.Carrier) {Δ : VirtualDieudonne p (LocalResidueClosure v.1)}
local notation "J" => U.field.Carrier
local notation "N" => (t.norm (U.frobenius.restrictScalars ℚ) d).val.1
local notation "M" => (Δ.realization.obj (Y.abelian.pDivisibleGroup p)).RationalSpace

include hf hD in
theorem FrobeniusEvaluation.crystal
    (q : CrystalComparison U Y Δ t.delta) {z : J ⊗[ℚ] A}
    (he : FrobeniusEvaluation D γ (N).val u z) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ (x : J ⊗[ℚ] A) (w : M), q.η (x * z) w = q.η x (Δ.pull p κ Y.abelian Y.abelian ((ρ) u).asHom w) := by
  let := Δ.charP
  let := Δ.perfect
  let := D.similitudeSubfieldField γ hD
  let P₀ := VirtualDatum.pullAction Δ (ρ)
  change ∀ (x : J ⊗[ℚ] A) (w : M), q.η (x * z) w = q.η x (P₀ u w)
  induction he with
  | generator =>
    intro x w
    have h := q.descent (x * (N).val) w
    have e : (virtualPhi U t.delta)^[d] (x * (N).val) = x :=
      (N).isUnit.mul_right_cancel ((virtualLatticeNorm D U t).1 (x * (N).val))
    rw [e] at h
    unfold P₀ pullAction
    dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Z.fieldAction_generator f hf]
    exact h.symm
  | scalar k =>
    intro x w
    rw [(commute_tensorScalar k x).eq]
    unfold P₀ pullAction
    dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Z.fieldAction_centre f hf]
    exact q.action _ _ _
  | add h₁ h₂ ih₁ ih₂ =>
    intro x w
    rw [mul_add, map_add, LinearMap.add_apply, ih₁, ih₂, map_add, LinearMap.add_apply, map_add]
  | mul h₁ h₂ ih₁ ih₂ =>
    intro x w
    rw [← mul_assoc, ih₂, ih₁, map_mul, Module.End.mul_apply]

end Langlands.Shimura.PEL.KottwitzPointCount
