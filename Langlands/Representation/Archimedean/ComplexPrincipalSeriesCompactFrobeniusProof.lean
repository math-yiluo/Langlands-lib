import Langlands.Representation.Archimedean.ComplexPrincipalSeriesCompactFrobeniusStatement
import Langlands.Representation.Archimedean.ComplexPermutationKType

open Langlands.LocalFactor.Archimedean

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open ComplexGramFormula ComplexPrincipalSeriesExtension ComplexPermutation

universe u

/-- A compact torus functional extends by taking its matrix coefficients and
using the linear compact-picture extension. -/
theorem complexPrincipalSeriesCompactFrobenius : ComplexPrincipalSeriesCompactFrobeniusStatement.{u} := by
  intro n ds V _ _ _ ρ hρ ℓ
  constructor
  · rintro ⟨T, hT, _⟩ a v
    rw [← hT (ρ (phaseMatrix a) v), T.isIntertwining, complexStandardRep_apply_apply, one_mul]
    have h := (T v).property.1.2 (fun i => phaseUnit (a i)) 1 1
    have ha : (Unitary.toUnits (phaseMatrix a) : Langlands.GeneralLinear n ℂ) =
        Langlands.GeneralLinear.Iwasawa.diagonalUnits (fun i => phaseUnit (a i)) :=
      Units.ext rfl
    simpa only [ha, Subgroup.coe_one, mul_one, hT v] using h
  · intro hℓ
    let m : V →ₗ[ℂ] (Matrix.unitaryGroup (Fin n) ℂ → ℂ) :=
      { toFun := fun v k => ℓ (ρ k v)
        map_add' := fun v w => funext fun k => by simp
        map_smul' := fun c v => funext fun k => by simp }
    have hTranslate (k : Matrix.unitaryGroup (Fin n) ℂ) (v : V) :
        m (ρ k v) = fun x => m v (x * k) := by
      funext x
      simp only [m, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Module.End.mul_apply]
    have hFin (v : V) :
        FiniteDimensional ℂ (Submodule.span ℂ
          (Set.range fun k : Matrix.unitaryGroup (Fin n) ℂ => fun x => m v (x * k))) := by
      apply Submodule.finiteDimensional_of_le (S₂ := m.range)
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨ρ k v, hTranslate k v⟩
    have hPhase (v : V) (a : Fin n → ℂˣ) (k : Matrix.unitaryGroup (Fin n) ℂ) :
        m v (phaseMatrix a * k) =
          principalSeriesCharacter ℂ n (complexPositionCharacter ds)
            (fun i => phaseUnit (a i)) * m v k := by
      change ℓ (ρ (phaseMatrix a * k) v) = _ * ℓ (ρ k v)
      rw [map_mul, Module.End.mul_apply, hℓ]
    let s := GramFormula.shiftedExponent n (complexPositionExponent ds)
    let F : V →ₗ[ℂ] (Langlands.GeneralLinear n ℂ → ℂ) := (extensionLinear s).comp m
    let T₀ : V →ₗ[ℂ] KF n ds := F.codRestrict _ fun v =>
      extension_mem_kFiniteFunctions (complexPositionExponent ds)
        (complexPositionCharacter_eq_phaseUnit_mul ds) (hρ ℓ v) (hFin v) (hPhase v)
    let T : ρ.IntertwiningMap (complexStandardRep n ds) :=
      T₀.intertwiningMap_of_isIntertwiningMap ρ (complexStandardRep n ds) fun k v => by
        apply Subtype.ext
        funext g
        change extension s (m (ρ k v)) g =
          (T₀ v : Langlands.GeneralLinear n ℂ → ℂ) (g * Unitary.toUnits k)
        change extension s (m (ρ k v)) g =
          Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℂ) (Unitary.toUnits k)
            (extension s (m v)) g
        rw [hTranslate]
        exact (congrFun (rightTranslation_extension (complexPositionExponent ds)
          (complexPositionCharacter_eq_phaseUnit_mul ds) (φ := m v)
          (hρ ℓ v) (hFin v) (hPhase v) k) g).symm
    have hT (v : V) : (T v : Langlands.GeneralLinear n ℂ → ℂ) 1 = ℓ v := by
      change extension s (m v) 1 = ℓ v
      rw [← map_one (Unitary.toUnits : Matrix.unitaryGroup (Fin n) ℂ →* _), extension_unitary]
      change ℓ (ρ 1 v) = ℓ v
      rw [map_one, Module.End.one_apply]
    refine ⟨T, hT, fun S hS => ?_⟩
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    apply sub_eq_zero.mp
    apply kFiniteEval_one_separating ds
    intro k
    rw [map_sub, map_sub, sub_eq_zero]
    simp only [Representation.IntertwiningMap.toLinearMap_apply]
    rw [← S.isIntertwining, ← T.isIntertwining]
    exact (hS (ρ k v)).trans (hT (ρ k v)).symm

end Langlands.Archimedean
