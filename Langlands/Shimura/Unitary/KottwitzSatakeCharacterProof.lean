import Langlands.Shimura.Unitary.KottwitzSatakeCharacterStatement
import Langlands.Shimura.Satake.ChartLevelTopology
import Langlands.Shimura.Satake.ChartSatakeFinite
import Langlands.Shimura.Satake.IntegralCharacterExtension
import Langlands.Representation.Induction.FiniteProductTensorBijectiveProof

/-! # Realization of chart Hecke characters by unramified principal series -/

noncomputable section

open NumberField IsDedekindDomain

set_option autoImplicit false

universe u v w uΩ

namespace Langlands.Shimura.KottwitzUnramified

open LevelHecke Satake SatakeAlgebra
open Induction.FiniteProductTensorBijective

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable (σ : SecondKindInvolution E K A) (n : ℕ)

/-- Every chart Hecke character acts on a nonzero fixed vector in an unramified principal
series, by extending the character to the cocharacter group algebra. -/
theorem sphericalHeckeCharacterRealization :
    SphericalHeckeCharacterRealizationStatement.{u, v, w, uΩ} σ n := by
  intro hn p hp c Ω _ _ _ ω
  classical
  let Λ := localCocharacters E K p n
  let ν := chartValuation c hp hn
  let S := ν.satake Ω
  have : Module.Finite S.range (AddMonoidAlgebra Ω Λ) := chartSatake_finite c hp hn Ω
  let e := AlgEquiv.ofInjective S ((chartCartanDatum c hp hn).satake_injective Ω)
  obtain ⟨χ, hχ⟩ := exists_algHom_extend S.range (ω.comp e.symm.toAlgHom)
  have hχS (a : LevelHeckeAlgebra Ω c.level) : χ (S a) = ω a := by
    have h := hχ (e a)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at h
    exact h
  let χmon := (χ.toMonoidHom.comp (AddMonoidAlgebra.of Ω Λ)).toHomUnits
  let ξ : c.torus →* Ωˣ := χmon.comp (torusVal c hp hn)
  have hξ : c.IsUnramifiedCharacter ξ := by
    intro t ht
    change χmon (torusVal c hp hn t) = 1
    rw [torusVal_of_mem_level c hp hn ht, map_one]
  let φ (x : LocalPoints σ p) := χ (AddMonoidAlgebra.single (ν x) 1)
  have hcov (b : c.borel) (x : LocalPoints σ p) :
      φ ((b : LocalPoints σ p) * x) = c.borelLine ξ b (φ x) := by
    rw [UnramifiedChart.borelLine_apply]
    change χ (AddMonoidAlgebra.single (ν ((b : LocalPoints σ p) * x)) 1) =
      χ (AddMonoidAlgebra.single (Multiplicative.toAdd (borelVal c hp hn b)) 1) *
        χ (AddMonoidAlgebra.single (ν x) 1)
    rw [ν.map_mem_mul _ _ b.2]
    change χ (AddMonoidAlgebra.single (chartVal c hp hn (b : LocalPoints σ p) + ν x) 1) = _
    rw [chartVal_of_mem_borel c hp hn b.2, ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
  have hK (k : c.level) (x : LocalPoints σ p) : φ (x * (k : LocalPoints σ p)) = φ x := by
    change χ (AddMonoidAlgebra.single (ν (x * (k : LocalPoints σ p))) 1) = _
    rw [ν.map_mul_mem _ _ k.2]
  let f₀ := Induction.smoothFunctionOf c.borel (c.borelLine ξ) φ hcov (chartOpenLevel c) hK
  have hfixed : f₀ ∈ fixedVectors (c.principalSeries ξ).representation c.level := by
    intro k
    exact smoothFunctions_ext c.borel (c.borelLine ξ) (hK k)
  let f : fixedVectors (c.principalSeries ξ).representation c.level := ⟨f₀, hfixed⟩
  let ev (x : LocalPoints σ p) := evalLinear c.borel (c.borelLine ξ) x
  refine ⟨ξ, hξ, f, ?_, ?_⟩
  · intro hf
    have h := congrArg (fun z : fixedVectors (c.principalSeries ξ).representation c.level =>
      ev 1 z.1) hf
    change χ (AddMonoidAlgebra.single (ν 1) 1) = 0 at h
    rw [ν.map_one, ← AddMonoidAlgebra.one_def, map_one] at h
    exact one_ne_zero h
  · intro a
    apply Subtype.ext
    apply smoothFunctions_ext c.borel (c.borelLine ξ)
    intro x
    change ev x (a • f).1 = ω a * φ x
    calc
      _ = ev x ((heckeFun a).sum fun q r => r •
          Induction.smoothInduced c.borel (c.borelLine ξ) (Quotient.out q) f₀) :=
        congrArg (ev x) (heckeAct_apply (c.principalSeries ξ).representation c.level c.level
          (show HeckeSpace Ω c.level c.level from a) f)
      _ = (heckeFun a).sum (fun q r => r * φ (x * Quotient.out q)) := by
        rw [map_finsuppSum]
        exact Finsupp.sum_congr fun q _ => by
          rw [map_smul]
          rfl
      _ = _ := by
        change (heckeFun a).sum
            (fun q r => r * χ (AddMonoidAlgebra.single (ν (x * Quotient.out q)) 1)) =
          ω a * χ (AddMonoidAlgebra.single (ν x) 1)
        rw [ν.sum_eval_mul_out Ω χ a x, hχS a]

end Langlands.Shimura.KottwitzUnramified
