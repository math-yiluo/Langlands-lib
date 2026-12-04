import Langlands.Shimura.PEL.HarrisTaylorCMComponentDifferential
import Langlands.Shimura.Unitary.HarrisUnitaryQuotientPolynomialKernels

/-! # Finite polynomial kernels of the norm-one derivatives on Harris automorphic forms -/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal Langlands.QuotientIntegration

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (χ : positiveRealScalars →* ℂˣ) {U : SmallCMLevel D}

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "M" => I → Matrix (Fin n) (Fin n) ℂ
local notation "𝔲" => HarrisUnitaryLieModel n I d
local notation "ν" => (D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "Forms" => fixedVectors (R := ℂ) (V := D.automorphicCharacterForms C z χ)
  (D.automorphicCharacterFiniteAction C z χ) Kf
local notation "πf" => D.automorphicCharacterLevelLieAction C z χ
  (D.positiveRealScalarStabilizer_ad C) Kf
local notation "Δ(" S "," i ")" => cmHarrisComponentLattice D C U ((S).archimedean i) ((S).finiteAdelic i)

local instance cmHarrisComponentKernelsFintypeEmb : Fintype I := Fintype.ofFinite I

private theorem intertwines_aeval_apply {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (f : V →ₗ[ℂ] W)
    {T : Module.End ℂ V} {T' : Module.End ℂ W}
    (h : ∀ v, f (T v) = T' (f v)) (p : Polynomial ℂ) (v : V) :
    f (Polynomial.aeval T p v) = Polynomial.aeval T' p (f v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply, map_smul]
    congr 1
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]

variable {m : ℕ} (X : Fin m → LinearMap.ker ((D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real))

/-- Polynomial kernels on fixed-level forms are finite-dimensional when the
norm-one directions span the kernel of the real multiplier differential. -/
theorem finiteDimensional_cmHarrisAutomorphic_squareSumKernel (S : CMHarrisCompactComponents D C U)
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (p : Polynomial ℂ) (hp : p.Monic) :
    Module.Finite ℂ
      (LinearMap.ker (Polynomial.aeval (∑ j, πf ((1 : ℂ) ⊗ₜ[ℝ] (X j).val) ^ 2) p)) := by
  let e := D.normOneRealLieChart C
  let Y : Fin m → 𝔲 := e ∘ X
  have hY : Submodule.span ℝ (Set.range Y) = ⊤ := by
    rw [show Set.range Y = e.toLinearMap '' Set.range X from Set.range_comp _ _,
      ← Submodule.map_span, hX, Submodule.map_top, LinearEquiv.range]
  let T : Module.End ℂ Forms := ∑ j, πf ((1 : ℂ) ⊗ₜ[ℝ] (X j).val) ^ 2
  let T' (i : S.index) := ∑ j, harrisUnitaryRealRightAction (Δ(S, i)) (Y j) ^ 2
  let f := cmHarrisAutomorphicSmoothRestriction D C χ S
  let fᵢ (i : S.index) := (LinearMap.proj i).comp f
  have hD (i : S.index) (j : Fin m) (v : Forms) :
      fᵢ i (πf ((1 : ℂ) ⊗ₜ[ℝ] (X j).val) v) =
        harrisUnitaryRealRightAction (Δ(S, i)) (Y j) (fᵢ i v) :=
    cmHarrisAutomorphicSmoothRestriction_normOneDirectional D C χ S (X j) v i
  have hT (i : S.index) (v : Forms) : fᵢ i (T v) = T' i (fᵢ i v) := by
    simp only [T, T', LinearMap.sum_apply, map_sum, pow_two, Module.End.mul_apply, hD]
  let A₀ := LinearMap.ker (Polynomial.aeval T p)
  let B₀ (i : S.index) := LinearMap.ker (Polynomial.aeval (T' i) p)
  let f₀ : A₀ →ₗ[ℂ] ∀ i, B₀ i :=
    LinearMap.pi fun i => ((fᵢ i).comp A₀.subtype).codRestrict (B₀ i) (by
      intro v
      apply LinearMap.mem_ker.mpr
      rw [LinearMap.comp_apply, ← intertwines_aeval_apply (fᵢ i) (hT i),
        Submodule.subtype_apply, LinearMap.mem_ker.mp v.2,
        map_zero])
  letI : Finite S.index := S.finite_index
  letI (i : S.index) : FiniteDimensional ℂ (B₀ i) :=
    letI := S.compact i
    finiteDimensional_harrisUnitarySmoothQuotient_squareSumKernel (Δ(S, i)) Y hY p hp
  haveI : IsNoetherian ℂ (∀ i, B₀ i) :=
    (IsNoetherian.iff_fg (K := ℂ) (V := ∀ i, B₀ i)).mpr inferInstance
  refine Module.Finite.of_injective f₀ ?_
  intro v w h
  apply Subtype.ext
  apply cmHarrisAutomorphicSmoothRestriction_injective D C χ S
  funext i
  exact congrArg (fun u : ∀ i, B₀ i => (u i).val) h

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
