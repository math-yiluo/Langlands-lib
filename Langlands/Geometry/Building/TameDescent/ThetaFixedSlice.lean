import Langlands.Geometry.Building.TameDescent.FixedPointApartmentDescent
import Langlands.Geometry.Building.IntegerAffineRootFibreInfinitude
import Langlands.Geometry.Building.ApartmentQuotientSegment

/-! # The affine slice through a fixed point in an apartment carrying a fixed torus -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- Every group morphism into a represented fixed subgroup has fixed composite. -/
theorem IsFixedPointRepresentation.comp_fixed
    {X : Scheme.{u}} {A C H : GroupScheme X} {Θ : Type u} [Group Θ]
    {θ : Θ →* Aut H} {c : C ⟶ H} (hc : IsFixedPointRepresentation θ c)
    (q : A ⟶ C) (t : Θ) : (q ≫ c) ≫ (θ t).asIso.hom = q ≫ c := by
  apply Grp.hom_ext
  rw [Grp.comp_hom_hom]
  exact (hc.2 _ _).mp ⟨q.hom.hom, (Grp.comp_hom_hom _ _).symm⟩ t

namespace IntegerValuationBuildingData

variable {k : Type u} [Field k]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  (B : IntegerValuationBuildingData v H)

/-- Evaluating a cocharacter at a unit acts on the apartment by the class
of the cocharacter scaled by the negative order of the unit. -/
theorem cocharacterPoints_smul_apartmentMap (c : cocharacterLattice B.S)
    (a : kˣ) (x : B.Apartment) :
    rationalPoints.map B.i (CocharacterUniformizer.cocharacterPoints k B.S c a) •
      B.apartmentMap x = B.apartmentMap
        ((Submodule.Quotient.mk ((-IntegerValuation.order v a) ⊗ₜ[ℤ] c) :
          TranslationSpace B.i) +ᵥ x) := by
  have h := B.centralizer_smul_apartmentMap (B.cocharacterCentralizerPoint c a) x
  rw [B.translation_cocharacterCentralizerPoint, cocharacterCentralizerPoint,
    ← rationalPoints.map_comp_apply, B.centralizer.comp_eq] at h
  exact h

end IntegerValuationBuildingData

namespace MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F

variable {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
variable [IsAffineHom H.X.hom] {B : BuildingData F H}
variable {Θ : Type u} [Group Θ] {θ : Θ →* Aut H}
variable {ρ : Θ →* Equiv.Perm B.ReducedBuilding}

/-- The interpolation in any translated chart between two fixed endpoints
is fixed, by the affine chart formula and compatibility on overlaps. -/
theorem IsThetaBuildingAction.fixes_lineMap (hρ : IsThetaBuildingAction F θ B ρ)
    (s : Θ) (g : rationalPoints H) {a b : B.Apartment}
    (ha : ρ s (B.translatedApartmentMap g a) = B.translatedApartmentMap g a)
    (hb : ρ s (B.translatedApartmentMap g b) = B.translatedApartmentMap g b)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ρ s (B.translatedApartmentMap g (AffineMap.lineMap a b t)) =
      B.translatedApartmentMap g (AffineMap.lineMap a b t) := by
  obtain ⟨c, e, he⟩ := hρ s
  let j := rationalPoints.map (θ s).asIso.hom g * c
  have h₁ (x : B.Apartment) :
      ρ s (B.translatedApartmentMap g x) = j • B.apartmentMap (e x) :=
    he.map_smul_apartmentMap g x
  rw [h₁] at ha hb
  have h₂ (x y : B.Apartment) (hxy : j • B.apartmentMap (e x) = g • B.apartmentMap y) :
      (g⁻¹ * j) • B.apartmentMap (e x) = B.apartmentMap y := by
    rw [mul_smul, hxy, inv_smul_smul]
  have hseg := B.apartment.smul_apartmentMap_lineMap_of_two_eq B.isConnectedReductive
    B.isMaximalSplitTorus (g⁻¹ * j) (e a) (e b) a b (h₂ a a ha) (h₂ b b hb) ht0 ht1
  rw [h₁, e.apply_lineMap]
  change j • B.apartment.apartmentMap (AffineMap.lineMap (e a) (e b) t) =
    g • B.apartment.apartmentMap (AffineMap.lineMap a b t)
  have hs := congrArg (fun y : B.ReducedBuilding => g • y) hseg
  simpa only [mul_smul, smul_inv_smul] using hs

private theorem theta_map_smul_of_fixed (hρ : IsThetaBuildingAction F θ B ρ)
    (s : Θ) {p : rationalPoints H} (hp : rationalPoints.map (θ s).asIso.hom p = p)
    (y : B.ReducedBuilding) : ρ s (p • y) = p • ρ s y := by
  obtain ⟨g, a, rfl⟩ := B.exists_smul_apartmentMap y
  obtain ⟨c, e, he⟩ := hρ s
  rw [← mul_smul, he.map_smul_apartmentMap, he.map_smul_apartmentMap, map_mul, hp,
    mul_assoc, mul_smul]

variable {S : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}

private theorem cocharacter_smul_translatedApartmentMap
    {i : S.toGrp ⟶ H} {g : rationalPoints H} {f : S ⟶ B.S}
    (hf : CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom = i)
    (c : cocharacterLattice S) (a : Kˣ) (x : B.Apartment) :
    rationalPoints.map i (CocharacterUniformizer.cocharacterPoints K S c a) •
        B.translatedApartmentMap g x =
      B.translatedApartmentMap g
        ((Submodule.Quotient.mk
          (cocharacterMapReal f ((-IntegerValuation.order (valuation F) a) ⊗ₜ[ℤ] c)) :
          TranslationSpace B.i) +ᵥ x) := by
  let z := CocharacterUniformizer.cocharacterPoints K S c a
  rw [← hf, rationalPoints.map_comp_apply, rationalPoints.map_comp_apply,
    rationalPoints_map_innerIso, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  change (g * rationalPoints.map B.i (rationalPoints.map (CommGroupScheme.groupHom f) z) *
    g⁻¹) • g • B.apartmentMap x = _
  rw [mul_smul, mul_smul, inv_smul_smul]
  have hz : rationalPoints.map (CommGroupScheme.groupHom f) z =
      CocharacterUniformizer.cocharacterPoints K B.S (c ≫ f) a := by
    change rationalPoints.map (CommGroupScheme.groupHom f)
      (rationalPoints.map (CommGroupScheme.groupHom c) _) =
      rationalPoints.map (CommGroupScheme.groupHom (c ≫ f)) _
    rw [← rationalPoints.map_comp_apply]
    rfl
  rw [hz, B.cocharacterPoints_smul_apartmentMap, cocharacterMapReal_tmul]
  rfl

/-- Through a fixed point in a chart carrying a pointwise fixed torus, the
affine slice in the directions of that torus is pointwise fixed. -/
def ThetaFixedSliceStatement : Prop :=
  ∀ (i : S.toGrp ⟶ H), (∀ s : Θ, i ≫ (θ s).asIso.hom = i) →
    IsThetaBuildingAction F θ B ρ →
    ∀ (g : rationalPoints H) (f : S ⟶ B.S),
      CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom = i →
      ∀ x : B.Apartment, (∀ s : Θ, ρ s (B.translatedApartmentMap g x) =
        B.translatedApartmentMap g x) →
        ∀ w : V S, ∀ s : Θ,
          ρ s (B.translatedApartmentMap g
            ((Submodule.Quotient.mk (cocharacterMapReal f w) : TranslationSpace B.i) +ᵥ x)) =
          B.translatedApartmentMap g
            ((Submodule.Quotient.mk (cocharacterMapReal f w) : TranslationSpace B.i) +ᵥ x)

set_option maxHeartbeats 1300000 in
/-- The translated slice is closed under cocharacter lattice translations
and segment interpolation. -/
theorem thetaFixedSlice : ThetaFixedSliceStatement (B := B) (S := S) (θ := θ) (ρ := ρ) := by
  intro i hi hρ g f hf x hx
  let L : V S →ₗ[ℝ] TranslationSpace B.i := (rootAnnihilator B.i).mkQ.comp (cocharacterMapReal f)
  let p (w : V S) : B.Apartment := L w +ᵥ x
  let E : Set (V S) := {w | ∀ s : Θ, ρ s (B.translatedApartmentMap g (p w)) =
    B.translatedApartmentMap g (p w)}
  have h0 : 0 ∈ E := by
    change ∀ s : Θ, ρ s (B.translatedApartmentMap g (L 0 +ᵥ x)) = _
    simpa only [map_zero, zero_vadd, p] using hx
  obtain ⟨a, ha⟩ := exists_order_eq_one F
  have hlat : ∀ w ∈ E, ∀ c : cocharacterLattice S, w + (-1 : ℝ) ⊗ₜ[ℤ] c ∈ E := by
    intro w hw c s
    let z := CocharacterUniformizer.cocharacterPoints K S c a
    have hz : rationalPoints.map (θ s).asIso.hom (rationalPoints.map i z) =
        rationalPoints.map i z := by rw [← rationalPoints.map_comp_apply, hi s]
    have hpoint : rationalPoints.map i z • B.translatedApartmentMap g (p w) =
        B.translatedApartmentMap g (p (w + (-1 : ℝ) ⊗ₜ[ℤ] c)) := by
      rw [cocharacter_smul_translatedApartmentMap hf c a, ha]
      change B.translatedApartmentMap g
        (L ((-1 : ℝ) ⊗ₜ[ℤ] c) +ᵥ (L w +ᵥ x)) = _
      rw [vadd_vadd, add_comm, ← map_add]
    rw [← hpoint, theta_map_smul_of_fixed hρ s hz, hw s]
  have hseg : ∀ w ∈ E, ∀ w' ∈ E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      w + t • (w' - w) ∈ E := by
    intro w hw w' hw' t ht0 ht1 s
    have hp : AffineMap.lineMap (p w) (p w') t = p (w + t • (w' - w)) := by
      simp only [AffineMap.lineMap_apply, p, vadd_vsub_vadd_cancel_right,
        vadd_vadd, map_add, map_smul, map_sub, add_comm (L w)]
    rw [← hp]
    exact hρ.fixes_lineMap s g (hw s) (hw' s) ht0 ht1
  exact fun w => mem_of_latticeTranslate_of_segment h0 hlat hseg w

end MaximalUnramified
end Langlands.Geometry.Building
