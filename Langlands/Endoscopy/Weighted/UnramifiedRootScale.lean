import Langlands.Endoscopy.Weighted.PairRootTransport
import Langlands.Endoscopy.Weighted.UnramifiedCoroot

/-! # Descent and integrality of the scale on a root coordinate -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable GeometricLie
open Geometry.Building.SplitIntegralPinning GroupScheme.LocalSplitCell
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 13000

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S}
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
local notation "pin" => C.P.toSplitPinning
local notation "α" => rationalConjugate F (inertiaFixedField F) C.M
local notation "Δ" => (inertiaFixedField F) ≃ₐ[F] (inertiaFixedField F)

namespace LocalLevi.ToralModel

/-- An inertia-equivariant geometric root coordinate with a model over the
inertia fixed field that detects integrality of the parameter. -/
structure UnramifiedCoordinate (A : C.ToralModel) (i : (pin).rootIndex) where
  geom : RootCoordinate (pin) i
  eval : L → rationalPoints M₀
  spec (s : L) : towerPoint Ω C.M (eval s) =
    overField Ω C.M (fieldRootPoint geom.line (s : Ω))
  inertia (τ : Gal(Ω/F)) : τ ∈ separableInertia F → ∀ s : Ω,
    τ • overField Ω C.M (fieldRootPoint geom.line s) =
      overField Ω C.M (fieldRootPoint geom.line (τ s))
  integral : C.Integral → ∀ s : L, eval s ∈ A.levi.baseChangeUnramified.integralPoints ↔
    0 ≤ ν (s : Ω)

section Binary
variable (A : C.ToralModel) (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1))
    {i : C.P.toSplitPinning.rootIndex}
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral i)

def upperChart : A.UnramifiedCoordinate i where
  geom := N.upperCoordinate r
  eval := A.unramifiedUpper r N
  spec := A.unramifiedUpper_spec r N
  inertia _ h := A.upper_transport r N (π.inertia h)
  integral := A.unramifiedUpper_integral_iff r N

def lowerChart : A.UnramifiedCoordinate ((pin).rootDatum.reflectionPerm i i) where
  geom := N.lowerCoordinate r (PinnedOrbit.two_ne_zero C.weylM i)
  eval := A.unramifiedLower r N
  spec := A.unramifiedLower_spec r N
  inertia _ h := A.lower_transport r N (π.inertia h)
  integral := A.unramifiedLower_integral_iff r N

end Binary

namespace UnramifiedCoordinate
variable {A : C.ToralModel} {i j : C.P.toSplitPinning.rootIndex}
    (X : A.UnramifiedCoordinate i) (Y : A.UnramifiedCoordinate j)
local notation "K₀" => A.levi.baseChangeUnramified.integralPoints

theorem parameter_mem (z : RegularCartan (pin)) {g : rationalPoints M₀} {s : Ω}
    (hg : towerPoint Ω C.M g = overField Ω C.M (fieldRootPoint X.geom.line s)) : s ∈ L := by
  apply (mem_inertiaFixedField_iff F s).mpr
  intro τ hτ
  have he : τ.restrictNormal (L) = 1 := by
    apply AlgEquiv.ext
    intro y
    exact (L).val.injective ((τ.restrictNormal_commutes (L) y).trans
      ((mem_inertiaFixedField_iff F _).mp y.property τ hτ))
  apply X.geom.injective z
  apply (overField Ω C.M).injective
  rw [← X.inertia τ hτ, ← hg, ← towerPoint_restrictNormal, he, rationalConjugate_one]

private theorem restrict_coe (τ : Gal(Ω/F)) (x : L) :
    (τ.restrictNormal (L) x : Ω) = τ (x : Ω) :=
  τ.restrictNormal_commutes (L) x

private theorem scale_value {σ : Δ} (c : (L)ˣ)
    (h : ∀ s : L, 0 ≤ ν ((c.val * σ s : L) : Ω) ↔ 0 ≤ ν (s : Ω)) :
    ν (c.val : Ω) = 0 := by
  have hc := h 1
  rw [map_one, mul_one, IntermediateField.coe_one, AddValuation.map_one] at hc
  have hd := h (σ.symm (c⁻¹).val)
  rw [AlgEquiv.apply_symm_apply, Units.mul_inv, IntermediateField.coe_one,
    AddValuation.map_one] at hd
  have ht := hd.mp le_rfl
  obtain ⟨τ, he⟩ := AlgEquiv.restrictNormalHom_surjective Ω σ.symm
  change τ.restrictNormal (L) = σ.symm at he
  rw [← he, restrict_coe τ, LocalField.algebraicExtensionAddValuation_invariant] at ht
  refine le_antisymm (le_trans (le_add_of_nonneg_right ht) ?_) (hc.mpr le_rfl)
  rw [← AddValuation.map_mul, ← IntermediateField.coe_mul, Units.mul_inv,
    IntermediateField.coe_one, AddValuation.map_one]

theorem scale_integral (h : C.Integral) {σ : Δ} {n : rationalPoints M₀} (hn : n ∈ K₀)
    (c : (L)ˣ) (hc : ∀ s : L, n * α σ (X.eval s) * n⁻¹ = Y.eval (c.val * σ s)) :
    ν (c.val : Ω) = 0 := by
  apply scale_value (σ := σ)
  intro s
  rw [← Y.integral h, ← hc, Subgroup.mul_mem_cancel_right _ (inv_mem hn),
    Subgroup.mul_mem_cancel_left _ hn,
    A.levi.mem_baseChangeUnramified_integralPoints_rationalConjugate_iff, X.integral h]

variable {Z : ToralPoint D (SeparableClosure F)} {m : Points (SeparableClosure F) C.M}
    {τ : Gal(SeparableClosure F/F)} (W : C.DefectAction Z m τ)

theorem transport (h : C.Integral) (z : RegularCartan (pin)) {n : rationalPoints M₀}
    (hn : n ∈ K₀) (hw : IsNormalizingPoint (pin).inclusion (sectionOver Ω (towerPoint Ω C.M n)) W.iso)
    (hij : C.correctedPermutation τ W.weyl i = j) :
    ∃ c : (L)ˣ, ν (c.val : Ω) = 0 ∧ ∀ s : L,
      n * α (τ.restrictNormal (L)) (X.eval s) * n⁻¹ = Y.eval (c.val * τ.restrictNormal (L) s) := by
  obtain ⟨d, hd⟩ := W.transport_unit hw hij X.geom Y.geom z
  have hgeo (s : L) : towerPoint Ω C.M (n * α (τ.restrictNormal (L)) (X.eval s) * n⁻¹) =
      overField Ω C.M (fieldRootPoint Y.geom.line (d.val * τ (s : Ω))) := by
    rw [map_mul, map_mul, map_inv, towerPoint_restrictNormal, X.spec, hd]
  have hd₁ := hgeo 1
  rw [IntermediateField.coe_one, map_one, mul_one] at hd₁
  let c : (L)ˣ := Units.mk0 ⟨d.val, Y.parameter_mem z hd₁⟩
    (fun e => d.ne_zero (congrArg (L).val e))
  have hc (s : L) : n * α (τ.restrictNormal (L)) (X.eval s) * n⁻¹ =
      Y.eval (c.val * τ.restrictNormal (L) s) := by
    apply towerPoint_injective (L) C.M
    rw [hgeo, Y.spec, IntermediateField.coe_mul, restrict_coe τ]
    rfl
  exact ⟨c, X.scale_integral Y h hn c hc, hc⟩

end UnramifiedCoordinate
end LocalLevi.ToralModel
end Langlands.Endoscopy.Weighted
