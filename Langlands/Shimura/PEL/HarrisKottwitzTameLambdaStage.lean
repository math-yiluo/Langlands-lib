import Langlands.LinearAlgebra.ModuleProductRingFactor
import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaReduction

/-! # The uniformizer stage of the tame Harris coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits ModuleCat NumberField
open scoped ChangeOfRings Pointwise
open Langlands.Coefficients.AdicSystem
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

private def quotientScalarCokernel {R : Type} [CommRing R] (r : R) (M : ModuleCat R)
    {N P : Submodule R M} (h : N ≤ P)
    (hP : ∀ x : M, x ∈ P ↔ ∃ y : M, r • y = x) :=
  ModuleCat.isColimitCokernelCofork (r • 𝟙 (ModuleCat.of R (M ⧸ N)))
    (ModuleCat.ofHom (Submodule.factor h)) (by
      intro y
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change (Submodule.Quotient.mk x : M ⧸ P) = 0 ↔
        ∃ y : M ⧸ N, r • y = Submodule.Quotient.mk x
      rw [Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hx
        obtain ⟨y, rfl⟩ := (hP x).mp hx
        exact ⟨Submodule.Quotient.mk y, rfl⟩
      · rintro ⟨y, hy⟩
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        have hz : r • z - x ∈ N := (Submodule.Quotient.eq N).mp hy
        have hrz : r • z ∈ P := (hP _).mpr ⟨z, rfl⟩
        simpa only [sub_sub_cancel] using P.sub_mem hrz (h hz))
    (Submodule.factor_surjective h)

private def quotientScalarCokernelIso {R : Type} [CommRing R] (r : R) (M X : ModuleCat R)
    {N P : Submodule R M} (e : X ≅ ModuleCat.of R (M ⧸ N)) (h : N ≤ P)
    (hP : ∀ x : M, x ∈ P ↔ ∃ y : M, r • y = x) :
    cokernel (r • 𝟙 X) ≅ ModuleCat.of R (M ⧸ P) :=
  cokernel.mapIso _ (r • 𝟙 (ModuleCat.of R (M ⧸ N))) e e (by
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]) ≪≫
    colimit.isoColimitCocone ⟨_, quotientScalarCokernel r M h hP⟩

private theorem quotientScalarCokernelIso_projection {R : Type} [CommRing R]
    (r : R) (M X : ModuleCat R) {N P : Submodule R M}
    (e : X ≅ ModuleCat.of R (M ⧸ N)) (h : N ≤ P)
    (hP : ∀ x : M, x ∈ P ↔ ∃ y : M, r • y = x) :
    cokernel.π (r • 𝟙 X) ≫ (quotientScalarCokernelIso r M X e h hP).hom =
      e.hom ≫ ModuleCat.ofHom (Submodule.factor h) := by
  have hc : cokernel.π (r • 𝟙 (ModuleCat.of R (M ⧸ N))) ≫
      (colimit.isoColimitCocone ⟨_, quotientScalarCokernel r M h hP⟩).hom =
      ModuleCat.ofHom (Submodule.factor h) :=
    colimit.isoColimitCocone_ι_hom ⟨_, quotientScalarCokernel r M h hP⟩
      WalkingParallelPair.one
  rw [quotientScalarCokernelIso, Iso.trans_hom, ← Category.assoc, cokernel.mapIso_hom,
    cokernel.π_desc, Category.assoc, hc]

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
variable {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat) (U : SmallTameLevel D p)
variable {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1)

private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "ordinary" => inverseOpposite (Kp.smallProductLevelFunctor.obj U).obj
local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ.1
local notation "Oλ" => CoefficientIntegers lam.1
local notation "𝔪" => IsLocalRing.maximalIdeal Oλ
local notation "places" => FinitePlacesAbove K ℓ.1
local notation "rings" => fun l : places => CoefficientIntegers l.1
local notation "ev" => Pi.evalRingHom rings lam
local notation "Λ" => (cmHarrisTameLambdaLattice Kp U ρ ℓ lam).action.V
local notation "full" => harrisLattice ρ ℓ.1 ordinary
local notation "m" => harrisCoefficientPrime ℓ.1
local notation "fullStage" k:arg => (harrisTorsionAction ρ ℓ.1 ordinary m k).V
local notation "rationalStage" k:arg => (powerReduction (coefficientScalarIdeal lam.1 m) k).obj Λ
local notation "lambdaStage" k:arg => (powerReduction 𝔪 k).obj Λ
local notation "projectedStage" k:arg => (extendScalars ev).obj (fullStage k)
local notation "component" => cmHarrisTameLambdaComponent Kp U ρ ℓ lam

/-- Extending the full rational-prime-power stage to the chosen coefficient ring
gives the corresponding rational-prime-power stage of the lattice at that place. -/
def cmHarrisTameLambdaRationalStageIso (k : ℕ) :
    projectedStage k ≅ rationalStage k := by
  classical
  let M (l : places) : ModuleCat (CoefficientIntegers l.1) :=
    (torsionAction (coefficientScalarIdeal l.1 m)
      (algebraicCompactCoefficientLattice ρ ℓ.1 l.1 ordinary).action k).V
  exact (extendScalars ev).mapIso (harrisTorsionEquiv ρ ℓ.1 ordinary m k).toModuleIso ≪≫
    Langlands.LinearAlgebra.ModuleProductRingProjection.extendScalarsProductModuleIso rings M lam

omit [IsCMField F] in
@[simp] theorem cmHarrisTameLambdaRationalStageIso_hom_one_tmul_mk (k : ℕ) (x : full) :
    (cmHarrisTameLambdaRationalStageIso Kp U ρ ℓ lam k).hom
      ((1 : Oλ) ⊗ₜ[Rcoeff, ev] (Submodule.Quotient.mk x : fullStage k)) =
        Submodule.Quotient.mk (component x) := by
  classical
  let M (l : places) : ModuleCat (CoefficientIntegers l.1) :=
    (torsionAction (coefficientScalarIdeal l.1 m)
      (algebraicCompactCoefficientLattice ρ ℓ.1 l.1 ordinary).action k).V
  let e := harrisTorsionEquiv ρ ℓ.1 ordinary m k
  simp only [cmHarrisTameLambdaRationalStageIso, Iso.trans_hom, ModuleCat.comp_apply,
    Functor.mapIso_hom, ExtendScalars.map_tmul]
  change (Langlands.LinearAlgebra.ModuleProductRingProjection.extendScalarsProductModuleIso
      rings M lam).hom ((1 : Oλ) ⊗ₜ[Rcoeff, ev] e (Submodule.Quotient.mk x)) = _
  rw [Langlands.LinearAlgebra.ModuleProductRingProjection.extendScalarsProductModuleIso_hom_one_tmul]
  rfl

omit [IsCMField F] in
private theorem rationalPower_le_maximalPower (k : ℕ) :
    (coefficientScalarIdeal lam.1 m ^ k • ⊤ : Submodule Oλ Λ) ≤ 𝔪 ^ k • ⊤ :=
  Submodule.smul_mono_left (pow_le_pow_left'
    ((Ideal.span_singleton_le_iff_mem 𝔪).mpr
      ((IsLocalRing.mem_maximalIdeal (m : Oλ)).mpr
        (harrisCoefficientPrime_not_isUnit ℓ.1 lam))) k)

omit [IsCMField F] in
private theorem mem_maximalPower {π : Oλ} (hπ : Irreducible π) (k : ℕ) (x : Λ) :
    x ∈ (𝔪 ^ k • ⊤ : Submodule Oλ Λ) ↔ ∃ y : Λ, π ^ k • y = x := by
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
  exact mem_principalPower_smul_top π k x

/-- On the chosen factor, imposing the uniformizer power on the full torsion
stage gives the maximal-ideal-power quotient of the single-place lattice. -/
def cmHarrisTameLambdaUniformizerStageIso {π : Oλ} (hπ : Irreducible π) (k : ℕ) :
    cokernel (π ^ k • 𝟙 (projectedStage k)) ≅ lambdaStage k :=
  quotientScalarCokernelIso (π ^ k) Λ (projectedStage k)
    (cmHarrisTameLambdaRationalStageIso Kp U ρ ℓ lam k)
    (rationalPower_le_maximalPower Kp U ρ ℓ lam k) (mem_maximalPower Kp U ρ ℓ lam hπ k)

omit [IsCMField F] in
/-- The comparison sends the cokernel class of a projected tensor to the
single-place reduction of its full-lattice representative. -/
@[simp] theorem cmHarrisTameLambdaUniformizerStageIso_hom_projection {π : Oλ}
    (hπ : Irreducible π) (k : ℕ) (x : full) :
    (cmHarrisTameLambdaUniformizerStageIso Kp U ρ ℓ lam hπ k).hom
      (cokernel.π (π ^ k • 𝟙 (projectedStage k))
        ((1 : Oλ) ⊗ₜ[Rcoeff, ev] (Submodule.Quotient.mk x : fullStage k))) =
      cmHarrisTameLambdaReduction Kp U ρ ℓ lam k (Submodule.Quotient.mk x) := by
  rw [← ModuleCat.comp_apply, cmHarrisTameLambdaUniformizerStageIso,
    quotientScalarCokernelIso_projection]
  exact congrArg (Submodule.factor (rationalPower_le_maximalPower Kp U ρ ℓ lam k))
    (cmHarrisTameLambdaRationalStageIso_hom_one_tmul_mk Kp U ρ ℓ lam k x)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
