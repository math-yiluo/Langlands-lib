import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMProjection
import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittDualAction
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPRational

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open scoped TensorProduct
open KottwitzLocal

namespace VirtualReference

variable
    {E K A : Type}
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
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {γ : D.rationalInvolution.similitudes}
    (Z : VirtualReference C P v r hAway γ)
local notation "F" => D.similitudeSubfield γ
variable (hD : D.IsDivision)
variable (I : RationalIdempotentImage (Z.diagonalEnd hD))
local notation "κ" => LocalResidueClosure v.1

namespace DiagonalIsogeny
variable {Z hD I} {B : AbelianScheme (Spec (.of (LocalResidueClosure v.1)))}
  {α : (D.similitudeSubfield γ) →+* End0 B}
  (e : Z.DiagonalIsogeny hD I B α)
local notation "X" => Z.X.abelian

variable [CharP (LocalResidueClosure v.1) p] [PerfectRing (LocalResidueClosure v.1) p]
    (Δ : VirtualDieudonne p (LocalResidueClosure v.1))
local notation "QW" => FractionRing (WittVector p κ)
local notation "S" => (Δ.realization.obj ((X).pDivisibleGroup p)).RationalSpace
local notation "T" => (Δ.realization.obj (B.pDivisibleGroup p)).RationalSpace
local notation "f" => VirtualWitt.dualRepresentation Δ (X) (AlgHom.id ℚ (End0 (X)))
local notation "π" => Δ.pull p κ (X) B e.project
local notation "ι" => Δ.pull p κ B (X) e.embed

variable {J : Type} [Field J] [Algebra ℚ J] [Algebra J (FractionRing (WittVector p (LocalResidueClosure v.1)))]
variable
    (η : (J ⊗[ℚ] A) →ₗ[J] Module.Dual (FractionRing (WittVector p (LocalResidueClosure v.1)))
      (Δ.realization.obj (Z.X.abelian.pDivisibleGroup p)).RationalSpace)
local notation "j" => VirtualForms.inclusion D γ J

/-- Project the dual isocrystal frame along the diagonal isogeny. -/
def projected : (J ⊗[ℚ] F) →ₗ[J] Module.Dual QW T := by
  exact ((π).dualMap.restrictScalars J).comp (η.comp (j).toLinearMap)

omit [CharP (LocalResidueClosure v.1) p] [PerfectRing (LocalResidueClosure v.1) p] in
theorem retract (y : T) : (ι) ((π) y) = y := by
  let := Δ.charP
  let := Δ.perfect
  rw [← LinearMap.comp_apply, ← Δ.pull_comp, e.embed_project]
  change Δ.pull p κ B B (homToHom0 (𝟙 B)) y = y
  rw [Δ.pull_ofHom, CategoryTheory.Functor.map_id, Δ.realization.map_id, LinearMap.baseChange_id]
  rfl

variable (ha : ∀ (a : A) (x : J ⊗[ℚ] A),
      VirtualWitt.dualRepresentation Δ Z.X.abelian (AlgHom.id ℚ (End0 Z.X.abelian)) (Z.X.action a) (η x) =
        η ((1 ⊗ₜ[ℚ] a) * x))
    (hb : ∀ b : D.similitudeSubfield γ, ∀ x : J ⊗[ℚ] A,
      VirtualWitt.dualRepresentation Δ Z.X.abelian (AlgHom.id ℚ (End0 Z.X.abelian)) (Z.ρ b) (η x) =
        η (x * (1 ⊗ₜ[ℚ] (b : A))))

omit [CharP (LocalResidueClosure v.1) p] [PerfectRing (LocalResidueClosure v.1) p]
include hb in
theorem projected_action (b : F) (z : J ⊗[ℚ] F) (y : T) :
    e.projected Δ η (z * (1 ⊗ₜ[ℚ] b)) y =
      e.projected Δ η z (Δ.pull p κ B B (α b).asHom y) := by
  let := Δ.charP
  let := Δ.perfect
  change η (j (z * _)) ((π) y) = η (j z) ((π) _)
  rw [map_mul, VirtualForms.inclusion_tmul, ← hb]
  change η (j z) (Δ.pull p κ (X) (X) (Z.ρ b).asHom ((π) y)) = _
  rw [← LinearMap.comp_apply _ (π), ← Δ.pull_comp, e.project_action, Δ.pull_comp]
  rfl

include ha hb in
theorem projected_embed (z : J ⊗[ℚ] F) (x : S) :
    e.projected Δ η z ((ι) x) = η (j z) x := by
  let := Δ.charP
  let := Δ.perfect
  have hd : f (Z.diagonalEnd hD) (η (j z)) = η (j z) := by
    apply (Z.diagonalEnd_fixed_iff hD (f) _).mpr
    intro b
    let := D.similitudeSubfieldField γ hD
    rw [ha, hb, ← VirtualForms.inclusion_tmul, ← map_mul, ← map_mul, mul_comm z]
  change η (j z) ((π) ((ι) x)) = _
  rw [← LinearMap.comp_apply _ (ι), ← Δ.pull_comp, e.project_embed]
  exact DFunLike.congr_fun hd x

include ha hb in
theorem projected_separates (hreg : IsRegularRational D γ) (hi : Function.Injective η)
    (hs : Submodule.span QW (Set.range η) = ⊤) (y : T)
    (hy : ∀ b : F, e.projected Δ η (1 ⊗ₜ[ℚ] b) y = 0) : y = 0 := by
  let := Δ.charP
  let := Δ.perfect
  have hz (z : J ⊗[ℚ] F) : e.projected Δ η z y = 0 := by
    induction z using TensorProduct.inductionOn with
    | add x z hx hz => rw [map_add, LinearMap.add_apply, hx, hz, zero_add]
    | tmul a b =>
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul,
        LinearMap.smul_apply, hy, smul_zero]
  have hx (x : J ⊗[ℚ] A) : η x ((π) y) = 0 := by
    obtain ⟨z, h⟩ := Z.diagonalEnd_range hD hreg (f) η hi ha hb x
    have h₁ := DFunLike.congr_fun h ((π) y)
    change η x (Δ.pull p κ (X) (X) (Z.diagonalEnd hD).asHom ((π) y)) = _ at h₁
    rw [← e.project_embed, Δ.pull_comp, LinearMap.comp_apply, e.retract] at h₁
    exact h₁.trans (hz z)
  have hy' : (π) y = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff QW _).mp
    intro g
    have hg : g ∈ Submodule.span QW (Set.range η) := by rw [hs]; trivial
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨x, rfl⟩ := hg; exact hx x
    | zero => rfl
    | add x z _ _ hx hz => rw [LinearMap.add_apply, hx, hz, zero_add]
    | smul a x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]
  exact (e.retract Δ y).symm.trans (by rw [hy', map_zero])

end DiagonalIsogeny
end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
