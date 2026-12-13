import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPRational

/-! # Transporting virtual frames by a rational isocrystal automorphism -/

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
    [Algebra ℚ A] [IsScalarTower ℚ E A]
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
namespace VirtualDatum

section
variable {k : Type} [Field k] {B : AbelianScheme (Spec (CommRingCat.of k))}
  {Y : DualWitness B} {Δ : VirtualDieudonne p k}

local notation "G" => B.pDivisibleGroup p
local notation "Gd" => (Y.dual P).pDivisibleGroup p
local notation "W" => WittVector p k
local notation "QW" => FractionRing W
local notation "M" => Δ.realization.obj G
local notation "S" => (M).RationalSpace

/-- Operator from the dual isocrystal to the original isocrystal induced by a form. -/
def frameOperator (i : Gd ≅ (G).dual Δ.exactness) (μ : Hom0 B (Y.dual P)) :=
  letI := Δ.charP
  letI := Δ.perfect
  (Δ.pull p k B (Y.dual P) μ).comp (extendDualLift QW (weilDualLift i)).toLinearMap

private theorem frameOperator_eq (i : Gd ≅ (G).dual Δ.exactness) (μ : Hom0 B (Y.dual P)) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ (φ : Module.Dual QW S) (a : QWˣ) (l : Module.Dual W (M).X),
      (∀ z, algebraMap W QW (l z) = (a : QW) * φ (1 ⊗ₜ[W] z)) →
      Δ.pull p k B (Y.dual P) μ (1 ⊗ₜ[W] weilDualLift i l) =
        (a : QW) • frameOperator i μ φ := by
  let := Δ.charP
  let := Δ.perfect
  intro φ a l hl
  have h : Module.Dual.baseChange QW l = (a : QW) • φ := by
    apply (TensorProduct.isBaseChange W (M).X QW).algHom_ext
    intro z
    change l z • (1 : QW) = (a : QW) * φ (1 ⊗ₜ[W] z)
    rw [Algebra.smul_def, mul_one, hl]
  rw [← extendDualLift_baseChange, h, map_smul, map_smul]
  rfl

/-- Precompose a frame with an automorphism commuting with the action,
Frobenius and descent. A scalar in the transported form changes the multiplier. -/
theorem IsVirtualFrame.transport {δ : D.rationalInvolution.Points J}
    {action : A →ₐ[ℚ] End0 B} {π : End0 B} {μ ν : Hom0 B (Y.dual P)}
    (hm : IsVirtualFrame (C := C) U B Y Δ δ action π μ) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ (u : S ≃ₗ[QW] S) (c : QWˣ),
      (∀ a z, Δ.pull p k B B (action a).asHom (u z) = u (Δ.pull p k B B (action a).asHom z)) →
      (∀ z, u ((M).rationalFrobenius z) = (M).rationalFrobenius (u z)) →
      (∀ z, u (Δ.pull p k B B π.asHom z) = Δ.pull p k B B π.asHom (u z)) →
      (∀ (i : Gd ≅ (G).dual Δ.exactness), IsWeilDual B Y Δ i → ∀ φ,
        u (frameOperator i ν (u.dualMap φ)) = (c : QW) • frameOperator i μ φ) →
      IsVirtualFrame (C := C) U B Y Δ δ action π ν := by
  let := Δ.charP
  let := Δ.perfect
  intro u c hA hF hπ hu
  obtain ⟨i, ι, η, d, hi, hι, hσ, hr, hinj, hspan, hlin, ha, hf, hp, hμ⟩ := hm
  let η' := u.dualMap.toLinearMap.toAddMonoidHom.comp η
  refine ⟨i, ι, η', c * d, hi, hι, hσ, hr, u.dualMap.injective.comp hinj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Submodule.span QW (Set.range (u.dualMap.toLinearMap ∘ η)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hspan, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr u.dualMap.surjective
  · intro a x
    change u.dualMap (η (a • x)) = _
    rw [hlin, map_smul]
    rfl
  · intro a x z
    exact (ha a x (u z)).trans (congrArg (η x) (hA a z))
  · intro x z
    change η _ (u ((M).rationalFrobenius z)) = _
    rw [hF]
    exact hf x (u z)
  · intro x z
    change η _ (u (Δ.pull p k B B π.asHom z)) = _
    rw [hπ]
    exact hp x (u z)
  · intro y
    obtain ⟨a, l, hl⟩ := exists_scaled_dual QW (η' y)
    have he : ∀ z, algebraMap W QW (l z) = (a : QW) * η' y (1 ⊗ₜ[W] z) := by
      intro z
      have hh := DFunLike.congr_fun hl (1 ⊗ₜ[W] z)
      change l z • (1 : QW) = _ at hh
      rw [Algebra.smul_def, mul_one] at hh
      exact hh
    refine ⟨a, l, he, ?_⟩
    intro x
    obtain ⟨b, m, hb, h⟩ := hμ y
    have H : η x (frameOperator i μ (η y)) = (d : QW) * ι (D.harrisHodgePELFormBaseChange C J x y) := by
      apply mul_left_cancel₀ b.ne_zero
      rw [← smul_eq_mul, ← map_smul, ← frameOperator_eq i μ _ b m hb, ← mul_assoc]
      exact h x
    change η x (u (Δ.pull p k B (Y.dual P) ν (1 ⊗ₜ[W] weilDualLift i l))) = _
    rw [frameOperator_eq i ν _ a l he, map_smul]
    change η x ((a : QW) • u (frameOperator i ν (u.dualMap (η y)))) = _
    rw [hu i hi, map_smul, map_smul, H, Units.val_mul, smul_eq_mul, smul_eq_mul]
    simp only [mul_assoc]

end
end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
