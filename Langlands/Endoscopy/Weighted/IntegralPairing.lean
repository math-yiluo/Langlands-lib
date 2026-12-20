import Langlands.Endoscopy.Weighted.IntegralGeometric
import Langlands.Endoscopy.Weighted.UnramifiedPairing

/-! # A single Frobenius value in the integral test for the torus pairing -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.LocalGalois
open Langlands.LocalGalois.Separable Langlands.BaseChange.Unitary Langlands.GroupTheory
open ValuativeRel Principal Unramified
open scoped CategoryTheory.MonObj

universe u

/-- A smooth affine model with connected special fibre for the geometric
points and Galois action in degree zero of a torus complex. -/
structure IntegralPointModel (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {U : Type*} [CommGroup U]
    (act : Gal(SeparableClosure K/K) →* MulAut U) where
  group : CommGroupScheme (Spec (CommRingCat.of K))
  model : IntegralModel 𝒪[K] K group.toGrp
  smooth : Smooth model.group.X.hom
  affine : IsAffineHom model.group.X.hom
  connected : ConnectedSpace (integralSpecialFibre K model.group).X.left
  coord : affinePoints group.toGrp (CommAlgCat.of K (SeparableClosure K)) ≃* U
  equivariant : ∀ σ x, coord (GaloisPoint.conjugate K (SeparableClosure K) group.toGrp σ x) =
    act σ (coord x)

namespace IntegralPointModel
variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {U : Type*} [CommGroup U]
    {act : Gal(SeparableClosure K/K) →* MulAut U} (M : IntegralPointModel K act)

local notation "Ω" => SeparableClosure K
local notation "Γ" => Gal(Ω/K)
local instance : Algebra 𝒪[K] (fixedFieldIntegers K) := Valuation.HasExtension.instAlgebraInteger
  (vR := ValuativeRel.valuation K) (vA := fixedFieldValuation K)
attribute [local instance] smooth affine connected

/-- The integral model map in the coordinates of the complex. -/
def inclusion : Lie.AffinePoints M.model.group (fixedFieldIntegers K) →* U :=
  M.coord.toMonoidHom.comp (geometricPoints K M.model)

theorem injective : Function.Injective M.inclusion :=
  M.coord.injective.comp (geometricPoints_injective K M.model)

theorem act_inclusion (σ : Γ) (a) :
    M.inclusion (pointAction K M.model.group σ a) = act σ (M.inclusion a) := by
  change M.coord (geometricPoints K M.model (pointAction K M.model.group σ a)) = _
  rw [geometricPoints_equivariant, M.equivariant]
  rfl

theorem mem_range_iff (b : U) : b ∈ Set.range M.inclusion ↔
    M.model.HasIntegralCoordinates Ω (M.coord.symm b) ∧
      ∀ i ∈ separableInertia K, act i b = b := by
  rw [show b ∈ Set.range M.inclusion ↔ M.coord.symm b ∈ Set.range (geometricPoints K M.model) from
    exists_congr fun _ => M.coord.eq_symm_apply.symm]
  rw [mem_geometricPoints_iff]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => ?_
  rw [← M.coord.injective.eq_iff, M.equivariant, M.coord.apply_symm_apply]

variable (φ : SeparableClosure K ≃ₐ[K] SeparableClosure K)
    (hφ : SepClosed.absoluteResidueHom K (SeparableClosure K) φ =
      Galois.FiniteField.arithmeticFrobenius 𝓀[K])

/-- Frobenius data with the unramified integral model points as domain. -/
def frobenius := integralGalois K φ hφ M.model.group

theorem lang : LangSurjective (integralPointArithmeticFrobenius K M.model.group) := by
  simpa only [pow_one] using langSurjective_integralPoints K M.model.group 1 Nat.one_pos

include hφ in
/-- For an unramified cocycle, integrality of the Frobenius value suffices.
The cocycle law forces inertia to fix all its values. -/
theorem range_of_frobenius (z : Γ → U) (hz : IsLocallyConstant z)
    (hc : ∀ σ τ, z (σ * τ) = z σ * act σ (z τ)) (hi : ∀ i ∈ separableInertia K, z i = 1)
    (hint : M.model.HasIntegralCoordinates Ω (M.coord.symm (z φ))) :
    ∀ σ, z σ ∈ Set.range M.inclusion := by
  have hfix (i : Γ) (h : i ∈ separableInertia K) : act i (z φ) = z φ := by
    have hh := hc φ (φ⁻¹ * i * φ)
    rw [show φ * (φ⁻¹ * i * φ) = i * φ by group, hc i, hi i h,
      hi _ ((separableInertia_normal K).conj_mem' i h φ), map_one, mul_one, one_mul] at hh
    exact hh
  obtain ⟨a, ha⟩ := (M.mem_range_iff (z φ)).mpr ⟨hint, hfix⟩
  have hp (n : ℕ) : z (φ ^ n) ∈ Set.range M.inclusion := by
    induction n with
    | zero => exact ⟨1, by rw [pow_zero, hi _ (separableInertia K).one_mem, map_one]⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨b * pointAction K M.model.group (φ ^ n) a, ?_⟩
      rw [map_mul, M.act_inclusion, ha, hb, pow_succ, hc]
  intro σ
  obtain ⟨τ, hτ, n, i, h, e⟩ := (FrobeniusDegrees.powers_dense K Ω φ hφ).inter_open_nonempty _
    (hz.isOpen_fiber (z σ)) ⟨σ, rfl⟩
  change z τ = z σ at hτ
  rw [← hτ, e, hc, hi _ h, map_one, mul_one]
  exact hp n

variable {V W U' V' Λ : Type*} [CommGroup V] [Group W] [TopologicalSpace W]
    [CommGroup U'] [TopologicalSpace U'] [CommGroup V'] [CommGroup Λ]
    {C : TorusComplex (Gal(SeparableClosure K/K)) U V} {D : TorusComplex W U' V'}
    {P : TorusComplex.Pairing C D}

include hφ in
/-- Triviality of the pairing from a single geometric integrality test,
unramifiedness of both cocycles, and the two valuation conditions. -/
theorem pairing_one (N : IntegralPointModel K C.act₀) (R : PointReciprocity P Λ)
    {x : (Γ → U) × V} {y : (W → U') × V'} (hx : C.IsCycle x) (hy : D.IsCycle y)
    (hu : ∀ i ∈ R.inertia, y.1 i = 1) (hd : ∀ a, R.val (C.d (N.inclusion a)) = 1)
    (hlc : IsLocallyConstant x.1) (hi : ∀ i ∈ separableInertia K, x.1 i = 1)
    (hint : N.model.HasIntegralCoordinates Ω (N.coord.symm (x.1 φ))) (hv : R.val x.2 = 1) :
    P.pair x y = 1 := by
  exact R.integral hx hy hu (N.frobenius φ hφ) N.lang N.inclusion N.injective
    N.act_inclusion hd hlc (N.range_of_frobenius φ hφ x.1 hlc hx.2.1 hi hint) hi hv

end IntegralPointModel
end Langlands.Endoscopy.Weighted
