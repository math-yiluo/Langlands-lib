import Langlands.Endoscopy.Weighted.PairPositions
import Langlands.Geometry.Building.UnramifiedFixedPointRootDescent

/-! # Rational classes via the offsets at the common toral target -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Nonstandard SimultaneousTransfer StableOrbit RationalLie GeometricLie
open GroupScheme.GaloisPointComparison LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie ENNReal
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 14000

private theorem offset_intertwine_iff {H : Type*} [Group H] (s : MulAut H) (a b x d : H) :
    a * (s a)⁻¹ * d⁻¹ * (d * s x * d⁻¹) = x * (b * (s b)⁻¹ * d⁻¹) ↔
      s (a⁻¹ * x * b) = a⁻¹ * x * b := by
  rw [map_mul, map_mul, map_inv]
  constructor
  · intro h
    have e := congrArg (fun y => a⁻¹ * y * d * s b) h
    group at e ⊢
    exact e
  · intro h
    have e := congrArg (fun y => a * y * (s b)⁻¹ * d⁻¹) h
    group at e ⊢
    exact e

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {b : RegularParameter π ρ S} {Z : ToralPoint D (SeparableClosure F)} {i : D.I}
local notation "L" => inertiaFixedField F
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
private local instance affine : IsAffineHom (M₀).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd C.M.X.hom (baseMap F (L))))
local notation "j₀" => _root_.CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))) C.P.inclusion
local notation "T₀" => MonoidHom.range (rationalPoints.map (j₀))
local notation "G₀" => rationalPoints (M₀)
local notation "Δ" => (inertiaFixedField F) ≃ₐ[F] (inertiaFixedField F)
local notation "α" => rationalConjugate F (inertiaFixedField F) C.M
local notation "ι" => rationalExtend F (inertiaFixedField F) C.M

namespace LocalLieFamily.PairPositions
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    {A : C.ToralModel} (P : U.PairPositions A b Z i)
variable {U}

/-- Galois action in the coordinates of the pinned diagonalizer. -/
def act : (Δ) →* MulAut (G₀) where
  toFun σ := MulAut.conj (positionDefect P.g σ) * (α) σ
  map_one' := by
    ext x : 1
    change positionDefect P.g 1 * (α) 1 x * (positionDefect P.g 1)⁻¹ = x
    rw [positionDefect, rationalConjugate_one, rationalConjugate_one, mul_inv_cancel,
      one_mul, inv_one, mul_one]
  map_mul' σ τ := by
    ext x : 1
    change positionDefect P.g (σ * τ) * (α) (σ * τ) x * (positionDefect P.g (σ * τ))⁻¹ =
      positionDefect P.g σ * (α) σ (positionDefect P.g τ * (α) τ x *
        (positionDefect P.g τ)⁻¹) * (positionDefect P.g σ)⁻¹
    simp only [positionDefect, rationalConjugate_mul, map_mul, map_inv]
    group

theorem act_apply (σ : Δ) (t : G₀) : P.act σ t =
    positionDefect P.g σ * (α) σ t * (positionDefect P.g σ)⁻¹ := rfl

theorem act_mem (σ : Δ) {t : G₀} (ht : t ∈ T₀) : P.act σ t ∈ T₀ := by
  rw [P.mem_torus_iff, target] at ht ⊢
  have hs := congrArg (Lie.baseChangeGaloisEquiv F (L) C.M σ) ht
  rw [conjugate_smul, conjugate_smul, RationalLie.conjugate_extend] at hs
  simp only [act_apply, positionDefect, mul_inv_rev, inv_inv, mul_smul, inv_smul_smul, hs]

theorem offset_mul (c : LeviClasses (U.y b)) (σ τ : Δ) :
    P.offset c (σ * τ) = P.offset c σ * P.act σ (P.offset c τ) := by
  simp only [act_apply, offset, positionDefect, rationalConjugate_mul, map_mul, map_inv]
  group

theorem intertwine_iff (c c' : LeviClasses (U.y b)) (t : G₀) :
    (∀ σ, P.offset c σ * P.act σ t = t * P.offset c' σ) ↔
      ∃ m : rationalPoints C.M, (ι) m = (P.change c)⁻¹ * t * P.change c' := by
  have e (σ : Δ) : P.offset c σ * P.act σ t = t * P.offset c' σ ↔
      (α) σ ((P.change c)⁻¹ * t * P.change c') = (P.change c)⁻¹ * t * P.change c' :=
    offset_intertwine_iff ((α) σ) (P.change c) (P.change c') t (positionDefect P.g σ)
  simp only [e]
  constructor
  · exact exists_rationalExtend_eq_of_fixed_of_isGalois F (L)
  · rintro ⟨m, hm⟩ σ
    rw [← hm, rationalConjugate_rationalExtend]

/-- Equality of rational classes is cohomology of their offsets under `act`. -/
theorem eq_iff (c c' : LeviClasses (U.y b)) :
    c = c' ↔ ∃ t ∈ T₀, ∀ σ, P.offset c σ * P.act σ t = t * P.offset c' σ := by
  constructor
  · rintro rfl
    exact ⟨1, (T₀).one_mem, fun σ => by rw [map_one, mul_one, one_mul]⟩
  rintro ⟨t, ht, h⟩
  obtain ⟨m, hm⟩ := (P.intertwine_iff c c' t).mp h
  have he : RationalLie.extend (L) (m • U.baseEndpoint b c') =
      RationalLie.extend (L) (U.baseEndpoint b c) := by
    rw [P.mem_torus_iff, target] at ht
    rw [extend_action, hm, mul_smul, P.same, mul_smul, ht,
      ← P.same c, inv_smul_smul]
  have hbase : m • U.baseEndpoint b c' = U.baseEndpoint b c := by
    apply Additive.toMul.injective
    exact Lie.kernelFieldExtension_injective (K := L) C.M (congrArg Additive.toMul he)
  exact ((U.orbit b).A.class_repr c).symm.trans
    (((rationalClass_eq_iff (SeparableClosure F) C.M (U.y b) ((U.orbit b).A.repr c)
      ((U.orbit b).A.repr c')).mpr ⟨m, hbase⟩).trans ((U.orbit b).A.class_repr c'))

theorem distinguished_iff (c : LeviClasses (U.y b)) :
    c = U.distinguished b ↔ ∃ t ∈ T₀, ∀ σ, P.offset c σ * P.act σ t = t := by
  simp only [P.eq_iff c (U.distinguished b), P.offset_origin, mul_one]

end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted
