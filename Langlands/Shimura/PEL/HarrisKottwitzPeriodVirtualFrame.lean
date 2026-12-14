import Langlands.Shimura.PEL.HarrisKottwitzPeriodIsometry

/-! # Virtual frames from isometries of the period space -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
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
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {r : ℕ}

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {U : FrobeniusExtension.{0} p r}
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "τ" => U.frobenius.restrictScalars ℚ
local notation "R" => D.rationalInvolution
local notation "H" => D.harrisHodgePELFormBaseChange C J

namespace CrystalPeriod.PeriodIsometry
attribute [local instance] invF invF'
section
variable {Q S : Type} [Field Q] [Algebra U.field.Carrier Q] [AddCommGroup S] [Module Q S]
  {σ : Q ≃+* Q} {F : S ≃ₛₗ[σ.toRingHom] S} {π : S →ₗ[Q] S}
  {hJ : ∀ a : U.field.Carrier, σ^[r] (algebraMap U.field.Carrier Q a) = algebraMap U.field.Carrier Q a}
  {B : Module.Dual Q S →ₗ[Q] S} {d : Qˣ}
  {P : FixedForm F π r hJ B d} {a : A → S →ₗ[Q] S} (e : PeriodIsometry C U P a)
local notation "N" => fixedDual F π r hJ

/-- The additive frame after inclusion into the full dual. -/
def coordinates : V →+ Module.Dual Q S := (N).subtype.toAddMonoidHom.comp e.frame.toAddMonoidHom

omit [IsScalarTower ℚ K A] in
theorem coordinates_span (h : Submodule.span Q (N : Set (Module.Dual Q S)) = ⊤) :
    Submodule.span Q (Set.range e.coordinates) = ⊤ := by
  have hr : Set.range e.coordinates = (N : Set (Module.Dual Q S)) := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact (e.frame y).property,
      fun hx => ⟨e.frame.symm ⟨x,hx⟩, congrArg Subtype.val (e.frame.apply_symm_apply ⟨x,hx⟩)⟩⟩
  rw [hr, h]
end

open VirtualDatum
variable {k : Type} [Field k] [CharP k p] [PerfectRing k p] {P : Prerequisites.{0}}
  {B : AbelianScheme (Spec (CommRingCat.of k))} {Y : DualWitness B} {Δ : VirtualDieudonne p k}
  [Algebra U.field.Carrier (FractionRing (WittVector p k))]
local notation "G" => B.pDivisibleGroup p
local notation "Gd" => (Y.dual P).pDivisibleGroup p
local notation "W" => WittVector p k
local notation "QW" => FractionRing W
local notation "M" => Δ.realization.obj G
local notation "S" => (M).RationalSpace
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "F" => crystalF M
local notation "ι" => algebraMap J QW
local notation "pull₀" => Δ.pull p k B B

omit [IsScalarTower ℚ K A] in
/-- The point associated to an isometry gives a virtual frame, including
its integral denominator condition for the polarization. -/
theorem isVirtualFrame (action : A →ₐ[ℚ] End0 B) (π : End0 B) (μ : Hom0 B (Y.dual P))
    (i : Gd ≅ (G).dual Δ.exactness) (hi : IsWeilDual B Y Δ i)
    (hbase : ∀ a : ℚ_[p], (ι) (algebraMap ℚ_[p] J a) = DieudonneModule.padicToWittFraction p k a)
    (he : ∀ z, (ι) (U.frobenius z) = (σ) ((ι) z))
    (hJ : ∀ z, (σ)^[r] ((ι) z) = (ι) z)
    (hfix : ∀ z, (σ)^[r] z = z → ∃ a : J, (ι) a = z)
    (hs : Submodule.span QW (fixedDual F ((pull₀) π.asHom) r hJ : Set (Module.Dual QW S)) = ⊤)
    (hc : Function.Commute F ((pull₀) π.asHom))
    (ha : ∀ b, Function.Commute F ((pull₀) (action b).asHom))
    (hF : ∀ l : Module.Dual QW S, (F) (frameOperator (Δ := Δ) i μ l) =
      (p : QW) • frameOperator (Δ := Δ) i μ (dualF F l))
    (d : QWˣ) (c : J) (hc' : (ι) c = d.val / (σ) d.val) (hm : (p : J) * c ≠ 0)
    (form : FixedForm F ((pull₀) π.asHom) r hJ (frameOperator (Δ := Δ) i μ) d)
    (e : PeriodIsometry C U form (fun b => (pull₀) (action b).asHom)) :
    IsVirtualFrame (C := C) U B Y Δ (e.operator hc he ha hF c hc' hm).point action π μ := by
  refine ⟨i, ι, e.coordinates, d, hi, hbase, he, ?_, ?_, e.coordinates_span hs, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact ⟨by rintro ⟨a,rfl⟩; exact hJ a, hfix z⟩
  · exact Subtype.val_injective.comp e.frame.injective
  · intro a x
    change (e.frame (a • x)).val = (ι) a • (e.frame x).val
    rw [map_smul, Submodule.coe_smul, algebraMap_smul]
  · intro b x z
    exact DFunLike.congr_fun (e.left b x) z
  · intro x z
    change (e.frame _).val ((F) z) = (σ) ((e.frame x).val z)
    rw [e.frame_phi]
    exact dualF_eval F _ _
  · intro x z
    exact DFunLike.congr_fun (e.frame_period hc he ha hF c hc' hm x) z
  · intro y
    obtain ⟨a, l, hl⟩ := exists_scaled_dual QW (e.frame y).val
    refine ⟨a,l, ?_, ?_⟩
    · intro z
      have hh := DFunLike.congr_fun hl (1 ⊗ₜ[W] z)
      change l z • (1 : QW) = _ at hh
      rw [Algebra.smul_def, mul_one] at hh
      exact hh
    · intro x
      change (e.frame x).val (Δ.pull p k B (Y.dual P) μ (1 ⊗ₜ[W] weilDualLift (Δ := Δ) i l)) = _
      rw [← extendDualLift_baseChange, hl, map_smul, map_smul, map_smul, smul_eq_mul]
      change (a : QW) * (e.frame x).val (frameOperator (Δ := Δ) i μ (e.frame y).val) = _
      rw [form.eval, e.pairing, mul_assoc]

end CrystalPeriod.PeriodIsometry
end Langlands.Shimura.PEL.KottwitzPointCount
