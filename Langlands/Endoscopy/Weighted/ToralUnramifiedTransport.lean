import Langlands.Endoscopy.Weighted.UnramifiedOrbitModel
import Langlands.Endoscopy.Weighted.IntegralLeviOrbit
import Langlands.GroupScheme.IntegralModel.TorusModelFibrewiseMaximal
import Langlands.GroupScheme.Torus.RelativeCommutativity

/-! # Integral transport in a Levi via its pinned torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLevi.ToralModel
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open GroupScheme.GaloisPointComparison Langlands.LocalGalois.Separable Nonstandard RationalLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000

attribute [local instance] actualDescentPointTop descentPointGroup
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} (A : C.ToralModel)
local notation "L" => inertiaFixedField F
local notation "M₀" => baseChanged F (L) C.M
local notation "U" => A.levi.baseChangeUnramified.integralPoints
local notation "B" => GroupScheme.baseChange (baseMap F (L))
private local instance affine : IsAffineHom (M₀).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd C.M.X.hom (baseMap F (L))))

local instance : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
local instance : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

/-- The torus inclusion in the integral Levi is closed, by maximality on the
 generic fibre and reductivity of the models. -/
theorem closed_map : IsClosedSubgroup A.map.hom := by
  let : Smooth C.M.X.hom := C.redM.smooth
  let : IsCommMonObj A.torus.group.X := A.relative.isCommMonObj
  have hmax := (maximalTorusBaseChange F (SeparableClosure F) C.M _ C.P.inclusion
    C.P.isTorus_torus C.P.isClosedSubgroup_inclusion).mpr C.P.isMaximalTorus
  exact (A.map.isClosedSubgroup_isFibrewiseMaximalTorus A.reductive hmax
    A.relative.isReductive).1

/-- Integral diagonalizability over the maximal unramified extension to the
specified vector. -/
def IntegralDiagonalization (x : Space C.M) (z : Space M₀) : Prop :=
  ∃ k : rationalPoints M₀, k ∈ U ∧ k • RationalLie.extend (L) x = z

/-- A common diagonal form with centralizer the pinned torus suffices for
integral conjugacy over the ground field. -/
theorem integral_transporter {x y : Space C.M} {z : Space M₀}
    (ht : (Lie.elementCentralizer M₀ z.toMul).IsRepresentedBy ((B).map C.P.inclusion))
    (hx : A.IntegralDiagonalization x z) (hy : A.IntegralDiagonalization y z) :
    ∃ k ∈ A.levi.integralPoints, k • x = y := by
  obtain ⟨k, hk, he⟩ := hx
  obtain ⟨l, hl, hf⟩ := hy
  have hr : IsReductive A.torus.baseChangeUnramified.group :=
    A.relative.isReductive.baseChange (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F))
  have hc : A.torus.baseChangeUnramified.HasConnectedFibres :=
    fun s => (hr.isConnectedReductive_residueFiber s).connectedSpace
  have hu : A.torus.baseChangeUnramified.integralPoints = (U).comap
      (rationalPoints.map ((B).map C.P.inclusion)) :=
    (A.map.baseChangeCoefficients (fixedFieldIntegers F) (L)).integralPoints_eq_comap
      (A.map.isClosedImmersion_baseChangeCoefficients (fixedFieldIntegers F) (L) A.closed_map)
  exact integral_transporter_of_common_target A.levi _ ht A.torus.baseChangeUnramified
    hr.smooth hc hu k l hk hl he hf

/-- Combine a transporter with integral Galois defects for the distinguished
orbit and integral diagonalization with bounds on compact stabilizers for
all integral representatives of the geometric class. -/
theorem integralOrbit_of_diagonalization {x : Space C.M} {z : Space M₀}
    (ht : (Lie.elementCentralizer M₀ z.toMul).IsRepresentedBy ((B).map C.P.inclusion))
    (hz : z ∈ unramifiedLattice A.levi)
    (g : rationalPoints M₀) (hg : g • RationalLie.extend (L) x = z)
    (hd : ∀ σ : (L) ≃ₐ[F] (L), g * (rationalConjugate F (L) C.M σ g)⁻¹ ∈ U)
    (hdiag : ∀ y : Space C.M, GeometricConjugate x y → y ∈ RationalLie.lattice A.levi →
      A.IntegralDiagonalization y z ∧ IntegralCompactSubgroups A.levi y) :
    IntegralOrbit A.levi x := by
  refine ⟨exists_integral_of_defect A.levi A.reductive x g (hg.symm ▸ hz) hd, ?_, ?_⟩
  · intro a b ha hb ia ib
    exact A.integral_transporter ht (hdiag a ha ia).1 (hdiag b hb ib).1
  · intro a ha ia
    exact (hdiag a ha ia).2

end Langlands.Endoscopy.Weighted.LocalLevi.ToralModel
