import Langlands.Shimura.PEL.HarrisTaylorCMComponentPolynomialKernels
import Langlands.Shimura.PEL.HarrisTaylorCMCompactComponentsProof
import Langlands.Shimura.Unitary.HarrisNormOneCasimir

/-!
# Admissible pieces of the automorphic forms with a positive real central character

Let `X_1, …, X_m` span the kernel of the real multiplier differential and let
`T = Σ_j R(X_j)²` act on the automorphic forms with positive real central character `χ`. For a
polynomial `p`, the forms annihilated by `p(T)` form a subspace stable under the finite-adelic
action (`cmHarrisCharacterSquareSumKernel_finiteAction_mem`), whose vectors fixed by
`inverseOpposite U` are finite-dimensional for a monic `p`, every sufficiently small level `U`
and a division algebra (`finiteDimensional_cmHarrisCharacterSquareSumKernel_fixed`). If `T` is
the square sum of a Casimir-adapted family, every form is annihilated by `p(T)` for some monic `p`
(`exists_monic_aeval_cmHarrisCharacterSquareSum`).

See `HarrisTaylorCMAutomorphicCharacterAdmissible.md`.
-/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal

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
  (χ : positiveRealScalars →* ℂˣ)
  {m : ℕ} (X : Fin m → LinearMap.ker
    ((D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real))

local notation "z" => D.positiveRealScalarStabilizer C
local notation "Aχ" => D.automorphicCharacterForms C z χ
local notation "πA" => D.automorphicCharacterLieAction C z χ (D.positiveRealScalarStabilizer_ad C)
local notation "σA" => D.automorphicCharacterFiniteAction C z χ

private theorem intertwines_aeval {V W : Type*} [AddCommMonoid V] [Module ℂ V]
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

/-- The sum of squares `T = Σ_j R(X_j)²` on the automorphic forms with character `χ`. -/
def cmHarrisCharacterSquareSum :
    Module.End ℂ (D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ) :=
  ∑ j, D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) χ
    (D.positiveRealScalarStabilizer_ad C) ((1 : ℂ) ⊗ₜ[ℝ] (X j).val) ^ 2

/-- The forms with character `χ` annihilated by `p(T)`. -/
def cmHarrisCharacterSquareSumKernel (p : Polynomial ℂ) :
    Submodule ℂ (D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ) :=
  LinearMap.ker (Polynomial.aeval (cmHarrisCharacterSquareSum D C χ X) p)

/-- The finite-adelic action commutes with `T`. -/
theorem cmHarrisCharacterSquareSum_finiteAction (h : D.rationalInvolution.FiniteAdelicPoints)
    (v : Aχ) :
    σA h (cmHarrisCharacterSquareSum D C χ X v) = cmHarrisCharacterSquareSum D C χ X (σA h v) := by
  have hc (x : D.complexLieAlgebra) (w : Aχ) : σA h (πA x w) = πA x (σA h w) :=
    LinearMap.congr_fun (D.automorphicCharacterFiniteAction_commute_lie C z χ
      (D.positiveRealScalarStabilizer_ad C) h x) w
  simp only [cmHarrisCharacterSquareSum, LinearMap.sum_apply, map_sum, pow_two,
    Module.End.mul_apply, hc]

/-- The finite-adelic action preserves the kernel of `p(T)`. -/
theorem cmHarrisCharacterSquareSumKernel_finiteAction_mem (p : Polynomial ℂ)
    (h : D.rationalInvolution.FiniteAdelicPoints) (v : Aχ)
    (hv : v ∈ cmHarrisCharacterSquareSumKernel D C χ X p) :
    σA h v ∈ cmHarrisCharacterSquareSumKernel D C χ X p := by
  change Polynomial.aeval (cmHarrisCharacterSquareSum D C χ X) p (σA h v) = 0
  rw [← intertwines_aeval (σA h) (cmHarrisCharacterSquareSum_finiteAction D C χ X h) p v]
  have hv' : Polynomial.aeval (cmHarrisCharacterSquareSum D C χ X) p v = 0 := hv
  rw [hv', map_zero]

/-- If the `X_j` form a Casimir-adapted family, every form with character `χ` is annihilated by
`p(T)` for a monic polynomial `p`. -/
theorem exists_monic_aeval_cmHarrisCharacterSquareSum (J : Finset (Fin m))
    (hJ : ∀ j ∈ J, (X j).val ∈ D.archimedeanCentralizerLie C)
    (hcenter : (∑ i, D.harrisEnvelopingSquare (X i).val -
        (2 : ℂ) • ∑ j ∈ J, D.harrisEnvelopingSquare (X j).val) ∈
      Subalgebra.center ℂ D.EnvelopingAlgebra)
    (v : Aχ) :
    ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval (cmHarrisCharacterSquareSum D C χ X) p v = 0 := by
  let toSmooth : Aχ →ₗ[ℂ] D.smoothFunctions :=
    (D.automorphicToSmooth C).comp (D.automorphicCharacterForms C z χ).subtype
  have hinj : Function.Injective toSmooth := fun v w h =>
    Subtype.ext (D.automorphicToSmooth_injective C h)
  have hT (w : Aχ) : toSmooth (cmHarrisCharacterSquareSum D C χ X w) =
      D.smoothHarrisSquareSum C (fun i => (X i).val) (toSmooth w) := by
    rw [CentralSimpleUnitaryData.smoothHarrisSquareSum_eq]
    simp only [cmHarrisCharacterSquareSum, LinearMap.sum_apply, map_sum, pow_two,
      Module.End.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change D.smoothLie C ((1 : ℂ) ⊗ₜ[ℝ] (X j).val)
      (D.smoothLie C ((1 : ℂ) ⊗ₜ[ℝ] (X j).val) (toSmooth w)) = _
    rw [CentralSimpleUnitaryData.smoothLie_tmul, one_smul]
  obtain ⟨⟨⟨_, _⟩, hK⟩, hZ⟩ := D.automorphicToSmooth_mem C v.1
  obtain ⟨p, hp, hpv⟩ := D.exists_monic_aeval_smoothHarrisSquareSum C (fun i => (X i).val) J hJ
    hcenter _ hK hZ
  refine ⟨p, hp, hinj ?_⟩
  rw [intertwines_aeval toSmooth hT, map_zero]
  exact hpv

/-- For a division algebra, a sufficiently small level `U` and a monic `p`, the forms with
character `χ` annihilated by `p(T)` and fixed by `inverseOpposite U` are finite-dimensional. -/
theorem finiteDimensional_cmHarrisCharacterSquareSumKernel_fixed
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (p : Polynomial ℂ) (hp : p.Monic)
    (U : SmallCMLevel D) :
    Module.Finite ℂ ↥(cmHarrisCharacterSquareSumKernel D C χ X p ⊓
      fixedVectors (R := ℂ) (V := D.automorphicCharacterForms C z χ) σA
        (inverseOpposite U.obj).subgroup) := by
  obtain ⟨S⟩ := cmHarrisCompactComponents D C U hdiv
  let Kf := (inverseOpposite U.obj).subgroup
  let πf := D.automorphicCharacterLevelLieAction C z χ (D.positiveRealScalarStabilizer_ad C) Kf
  let Tf : Module.End ℂ (fixedVectors (R := ℂ) (V := D.automorphicCharacterForms C z χ) σA Kf) := ∑ j, πf ((1 : ℂ) ⊗ₜ[ℝ] (X j).val) ^ 2
  have hfin : Module.Finite ℂ (LinearMap.ker (Polynomial.aeval Tf p)) :=
    finiteDimensional_cmHarrisAutomorphic_squareSumKernel D C χ X S hX p hp
  have hTf (w : fixedVectors (R := ℂ) (V := D.automorphicCharacterForms C z χ) σA Kf) :
      (fixedVectors (R := ℂ) (V := D.automorphicCharacterForms C z χ) σA Kf).subtype (Tf w) =
        cmHarrisCharacterSquareSum D C χ X ((fixedVectors (R := ℂ) (V := D.automorphicCharacterForms C z χ) σA Kf).subtype w) := by
    simp only [Tf, cmHarrisCharacterSquareSum, LinearMap.sum_apply, map_sum, pow_two,
      Module.End.mul_apply]
    rfl
  let Fx := fixedVectors (R := ℂ) (V := D.automorphicCharacterForms C z χ) σA Kf
  let ψ : LinearMap.ker (Polynomial.aeval Tf p) →ₗ[ℂ]
      ↥(cmHarrisCharacterSquareSumKernel D C χ X p ⊓ Fx) :=
    { toFun := fun v => ⟨v.1.1, by
        refine ⟨?_, v.1.2⟩
        change Polynomial.aeval (cmHarrisCharacterSquareSum D C χ X) p (Fx.subtype v.1) = 0
        rw [← intertwines_aeval _ hTf, LinearMap.mem_ker.mp v.2, map_zero]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hψ : Function.Surjective ψ := by
    intro v
    refine ⟨⟨⟨v.1, v.2.2⟩, ?_⟩, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change Fx.subtype (Polynomial.aeval Tf p ⟨v.1, v.2.2⟩) = 0
    rw [intertwines_aeval _ hTf]
    exact LinearMap.mem_ker.mp v.2.1
  exact Module.Finite.of_surjective ψ hψ

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
