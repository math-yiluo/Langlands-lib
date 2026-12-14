import Langlands.Representation.Unramified.TwoBlockHeckeEigenfunction
import Langlands.Representation.Smooth.IsotypicSeparation

/-! # Spherical coefficients of isotypic local representations -/

noncomputable section

namespace Langlands.Unramified

open MeasureTheory Langlands.Correspondence Langlands.BaseChange Langlands.Hecke

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u v w
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (r : ℕ)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V)

/-- Coefficient with spherical vector on the right and arbitrary algebraic functional. -/
def sphericalHeckeCoefficient (x : fixedVectors ρ (sphericalSubgroup F r)) (L : V →ₗ[ℂ] ℂ)
    (g : GeneralLinear (r + 1) F.Carrier) : ℂ := L (ρ g x.val)

local notation "K" => sphericalOpenSubgroup F r
local notation "μ" => sphericalHaar F r

variable {A : AutomorphicObject.{u,w} F r.succPNat} {s : Eigenvalues (r + 1)}

/-- Separating projections onto a single local type determine the entire
spherical action on a smooth representation. -/
theorem integratedAction_eq_of_separating (hρ : IsSmooth ρ)
    (hsep : HasSeparatingIntertwiners ρ A.obj.representation)
    (hA : HasSphericalHeckeSpectrum F A s)
    {ω : SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ} (hω : IsSatakeCharacter F r s ω)
    (x : fixedVectors ρ (sphericalSubgroup F r)) (f : SphericalHeckeAlgebra F r) :
    integratedAction μ ρ hρ (HeckeAlgebra.Corner.toBiInvariant μ K
      (sphericalOpenSubgroup_isCompact F r) f).val x.val = ω f • x.val := by
  obtain ⟨ω', hω', hact⟩ := exists_isSatakeCharacter_of_hasSphericalHeckeSpectrum hA
  rw [hω'.unique hω] at hact
  apply sub_eq_zero.mp
  apply hsep
  intro T
  have ht : T x.val ∈ fixedVectors A.obj.representation (sphericalSubgroup F r) := by
    intro k
    exact (Representation.IntertwiningMap.isIntertwining ρ A.obj.representation T k.val x.val).symm.trans (congrArg T (x.property k))
  rw [map_sub, map_smul, integratedAction_intertwiner μ hρ A.obj.isSmooth, sub_eq_zero]
  have he := LinearMap.congr_fun (hact f) ⟨T x.val, ht⟩
  rw [Module.algebraMap_end_apply] at he
  exact congrArg Subtype.val he

/-- Every coefficient with a spherical vector has the spectrum of the local type. -/
theorem isSphericalHeckeEigenfunction_of_separating (hρ : IsSmooth ρ)
    (hsep : HasSeparatingIntertwiners ρ A.obj.representation)
    (hA : HasSphericalHeckeSpectrum F A s)
    (x : fixedVectors ρ (sphericalSubgroup F r)) (L : V →ₗ[ℂ] ℂ) :
    IsSphericalHeckeEigenfunction F r s (sphericalHeckeCoefficient F r ρ x L) := by
  obtain ⟨ω, hω, _⟩ := exists_isSatakeCharacter_of_hasSphericalHeckeSpectrum hA
  constructor
  · intro g k
    have hk : ρ k.val x.val = x.val := x.property ⟨k.val, k.property⟩
    simp only [sphericalHeckeCoefficient, map_mul, Module.End.mul_apply, hk]
  intro g
  let M := L.comp (ρ g)
  have he (h : GeneralLinear (r + 1) F.Carrier) :
      sphericalHeckeCoefficient F r ρ x L (g * h) = M (ρ h x.val) := by
    rw [sphericalHeckeCoefficient, map_mul]
    rfl
  simp_rw [he]
  refine ⟨?_, ω, hω, fun f => ?_⟩
  · exact ((orbitMap_locallyConstant ρ (hρ x.val)).comp M).continuous
  · have hh := congrArg M (integratedAction_eq_of_separating F r ρ hρ hsep hA hω x f)
    rw [integratedAction_dual, map_smul, smul_eq_mul] at hh
    simp only [map_one, Module.End.one_apply]
    exact hh

end Langlands.Unramified
