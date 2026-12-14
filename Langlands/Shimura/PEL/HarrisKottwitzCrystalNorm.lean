import Langlands.Shimura.PEL.HarrisKottwitzCrystalDescent
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateLatticeProof

/-! # Crystalline realization of the ordered norm and its multiplier -/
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
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}


private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {U : FrobeniusExtension.{0} p r}
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "τ" => U.frobenius.restrictScalars ℚ
local notation "R" => D.rationalInvolution
variable (t : KottwitzTriple D p U.field.Carrier)
local notation "N" => t.norm τ r

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
/-- Rotation by one step of the ordered norm. -/
theorem KottwitzTriple.rotate_norm :
    t.delta.val.1.val * AlgebraInvolution.changeCoefficients (τ).toAlgHom (N).val.1.val =
      (N).val.1.val * t.delta.val.1.val := by
  have h (i : ℕ) : t.delta * (R).pointsEquiv τ (t.norm τ i) =
      t.norm τ i * (R).pointsEquiv ((τ) ^ i) t.delta := by
    induction i with
    | zero =>
      have hone : (R).pointsEquiv (1 : J ≃ₐ[ℚ] J) t.delta = t.delta := by
        change (R).pointsMap (AlgHom.id ℚ J) t.delta = t.delta
        rw [AlgebraInvolution.pointsMap_id]; rfl
      simp only [norm, List.range_zero, List.map_nil, List.prod_nil, map_one, pow_zero,
        hone, mul_one, one_mul]
    | succ i ih =>
      rw [norm_succ, map_mul, ← mul_assoc, ih, pow_succ' (τ)]
      exact congrArg (fun z => t.norm τ i * (R).pointsEquiv ((τ)^i) t.delta * z)
        ((R).pointsMap_apply_apply ((τ)^i).toAlgHom (τ).toAlgHom t.delta)
  have hs : (τ) ^ r = 1 := by
    ext x
    rw [AlgEquiv.coe_pow]
    change (⇑U.frobenius)^[r] x = x
    rw [← AlgEquiv.coe_pow, U.cyclic.pow_eq_one]
    rfl
  have hr := h r
  rw [hs] at hr
  change t.delta * _ = _ * (R).pointsMap (AlgHom.id ℚ J) t.delta at hr
  rw [AlgebraInvolution.pointsMap_id] at hr
  exact congrArg (fun g : (R).Points J => g.val.1.val) hr

namespace VirtualDatum
variable {k : Type} [Field k] {B : AbelianScheme (Spec (CommRingCat.of k))}
    {Y : DualWitness B} {Δ : VirtualDieudonne p k}
    {action : A →ₐ[ℚ] End0 B} {π : End0 B} {μ : Hom0 B (Y.dual P)}
local notation "GB" => B.pDivisibleGroup p
local notation "Gd" => (Y.dual P).pDivisibleGroup p
local notation "W" => WittVector p k
local notation "QW" => FractionRing W
local notation "M" => Δ.realization.obj GB
local notation "S" => (M).RationalSpace
local notation "H" => D.harrisHodgePELFormBaseChange C J

/-- A frame carrying the period multiplier and the rationalized pairing equation. -/
structure NormFrame (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)) (Y : DualWitness B) (Δ : VirtualDieudonne p k)
    (action : A →ₐ[ℚ] End0 B) (π : End0 B) (μ : Hom0 B (Y.dual P)) where
  frame : letI := Δ.charP
          letI := Δ.perfect
          CrystalFrame Δ (a := action) (π := π) (N).val.1.val
  dual : (Y.dual P).pDivisibleGroup p ≅ (GB).dual Δ.exactness
  weil : IsWeilDual B Y Δ dual
  scale : QWˣ
  pairing : letI := Δ.charP
            letI := Δ.perfect
            ∀ x y, frame.coord x (frameOperator dual μ (frame.coord y)) =
              (scale : QW) * frame.embedding (D.harrisHodgePELFormBaseChange C J x y)

theorem IsVirtualFrame.normFrame (hm : IsVirtualFrame (C := C) U B Y Δ t.delta action π μ) :
    Nonempty (NormFrame t C Y Δ action π μ) := by
  let := Δ.charP
  let := Δ.perfect
  obtain ⟨i, ι, η, d, hi, hι, _, _, hinj, hspan, hlin, ha, _, hp, hμ⟩ := hm
  have hN (x : V) (z : S) : η (x * (N).val.1.val) z = η x (Δ.pull p k B B π.asHom z) := by
    have he := hp (x * (N).val.1.val) z
    have hx : (virtualPhi U t.delta)^[r] (x * (N).val.1.val) = x :=
      (N).val.1.isUnit.mul_right_cancel ((virtualLatticeNorm D U t).1 _)
    rw [hx] at he
    exact he.symm
  refine ⟨⟨⟨ι, hι, η, hinj, hspan, hlin, ha, hN⟩, i, hi, d, ?_⟩⟩
  intro x y
  obtain ⟨a, l, hl, hh⟩ := hμ y
  have he : Module.Dual.baseChange QW l = (a : QW) • η y := by
    apply (TensorProduct.isBaseChange W (M).X QW).algHom_ext
    intro z
    change l z • (1 : QW) = (a : QW) * η y (1 ⊗ₜ[W] z)
    rw [Algebra.smul_def, mul_one, hl]
  have h := hh x
  change η x (Δ.pull p k B (Y.dual P) μ (1 ⊗ₜ[W] weilDualLift i l)) = _ at h
  rw [← extendDualLift_baseChange, he, map_smul, map_smul, map_smul, smul_eq_mul, mul_assoc] at h
  exact a.isUnit.mul_left_cancel h

/-- Retain coordinates for the ordered norm of a framed virtual object. -/
def IsVirtualFrame.chooseNormFrame (hm : IsVirtualFrame (C := C) U B Y Δ t.delta action π μ) :
    NormFrame t C Y Δ action π μ := (hm.normFrame t).some

variable {t} (e : NormFrame t C Y Δ action π μ) (q : ℚˣ)
local notation "Pπ" => Δ.pull p k B B π.asHom
include e

omit [IsScalarTower ℚ K A] in
theorem NormFrame.pullback (hq : Y.rationalPullback P Y π.asHom μ = (q : ℚ) • μ) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ φ : Module.Dual QW S, Pπ (frameOperator e.dual μ (φ.comp Pπ)) =
      ((q : ℚ) : QW) • frameOperator e.dual μ φ := by
  let := Δ.charP
  let := Δ.perfect
  intro φ
  have h := congrArg (Δ.pull p k B (Y.dual P)) hq
  unfold DualWitness.rationalPullback at h
  rw [Δ.pull_comp, Δ.pull_comp, Δ.pull_smul] at h
  change Pπ (Δ.pull p k B (Y.dual P) μ (extendDualLift QW (weilDualLift e.dual) (φ.comp Pπ))) = _
  rw [weilDualLift_rational e.dual e.weil]
  exact DFunLike.congr_fun h (extendDualLift QW (weilDualLift e.dual) φ)

omit [IsScalarTower ℚ K A] in
theorem NormFrame.scale_form (hq : Y.rationalPullback P Y π.asHom μ = (q : ℚ) • μ)
    (x y : V) : (H) (x * (N).val.1.val) (y * (N).val.1.val) =
      algebraMap ℚ J (q : ℚ) * (H) x y := by
  let := Δ.charP
  let := Δ.perfect
  let : Algebra ℚ_[p] QW := (DieudonneModule.padicToWittFraction p k).toAlgebra
  let : CharZero QW := Algebra.charZero_of_charZero ℚ_[p] QW
  have he : e.frame.coord (y * (N).val.1.val) = (e.frame.coord y).comp Pπ :=
    LinearMap.ext (e.frame.right y)
  apply e.frame.embedding.injective
  apply e.scale.isUnit.mul_left_cancel
  rw [← e.pairing, e.frame.right, he, e.pullback q hq, map_smul, smul_eq_mul, e.pairing,
    map_mul, eq_ratCast, map_ratCast, mul_left_comm]

omit [IsScalarTower ℚ K A] in
/-- The similitude scalar of the ordered norm is the scalar in the rational
polarization identity. -/
theorem NormFrame.multiplier (hq : Y.rationalPullback P Y π.asHom μ = (q : ℚ) • μ) :
    (N).val.2 = Units.map (algebraMap ℚ J).toMonoidHom q := by
  let := D.simple
  obtain ⟨x, hx⟩ : ∃ x : V, (H) 1 x ≠ 0 := by
    by_contra! h
    exact one_ne_zero ((D.harrisHodgePELFormBaseChange_nondegenerate C J).1 _ h)
  have h := e.scale_form q hq 1 x
  have hn := (((R).baseChange J).mem_similitudes_iff (N).val).mp (N).property
  rw [D.harrisHodgePELFormBaseChange_right, mul_assoc, hn, ← Algebra.commutes,
    ← Algebra.smul_def, map_smul, smul_eq_mul] at h
  exact Units.ext (mul_right_cancel₀ hx h)

end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
