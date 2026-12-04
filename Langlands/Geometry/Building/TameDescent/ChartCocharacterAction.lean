import Langlands.Geometry.Building.TameDescent.ThetaFixedSlice
import Langlands.Geometry.Building.TameDescent.IntegerBuildingChartRigidity

/-! # The action of a chart automorphism on the directions of its torus -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k : Type u} [Field k]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  (B : IntegerValuationBuildingData v H)

private theorem transported_lineMap_eq
    {θ : rationalPoints H →* rationalPoints H} {c : rationalPoints H}
    {e : B.Apartment ≃ᵃ[ℝ] B.Apartment} {Φ : Equiv.Perm B.ReducedBuilding}
    (hΦ : KPApartmentData.IsChartIso B.apartment B.apartment θ c e Φ)
    {g h : rationalPoints H} {a b a' b' : B.Apartment}
    (ha : Φ (B.translatedApartmentMap g a) = B.translatedApartmentMap h a')
    (hb : Φ (B.translatedApartmentMap g b) = B.translatedApartmentMap h b')
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Φ (B.translatedApartmentMap g (AffineMap.lineMap a b t)) =
      B.translatedApartmentMap h (AffineMap.lineMap a' b' t) := by
  let j := θ g * c
  have h₁ (x : B.Apartment) :
      Φ (B.translatedApartmentMap g x) = j • B.apartmentMap (e x) :=
    hΦ.map_smul_apartmentMap g x
  rw [h₁] at ha hb
  have h₂ (x y : B.Apartment) (hxy : j • B.apartmentMap (e x) = h • B.apartmentMap y) :
      (h⁻¹ * j) • B.apartmentMap (e x) = B.apartmentMap y := by
    rw [mul_smul, hxy, inv_smul_smul]
  have hs := B.apartment.smul_apartmentMap_lineMap_of_two_eq B.isConnectedReductive
    B.isMaximalSplitTorus (h⁻¹ * j) (e a) (e b) a' b' (h₂ a a' ha) (h₂ b b' hb) ht0 ht1
  rw [h₁, e.apply_lineMap]
  change j • B.apartment.apartmentMap (AffineMap.lineMap (e a) (e b) t) =
    h • B.apartment.apartmentMap (AffineMap.lineMap a' b' t)
  simpa only [mul_smul, smul_inv_smul] using
    congrArg (fun y : B.ReducedBuilding => h • y) hs

/-- At an order-one unit, a cocharacter of a torus carried by a translated
apartment acts by its negative class in the translation space. -/
theorem cocharacterPoints_smul_translatedApartmentMap {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : S.toGrp ⟶ H} {g : rationalPoints H} {f : S ⟶ B.S}
    (hf : CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom = i) {π : kˣ}
    (hπ : IntegerValuation.order v π = 1) (c : cocharacterLattice S) (y : B.Apartment) :
    rationalPoints.map i
        (CocharacterUniformizer.cocharacterPoints k S c π) • B.translatedApartmentMap g y =
      B.translatedApartmentMap g
        ((Submodule.Quotient.mk (cocharacterMapReal f ((-1 : ℝ) ⊗ₜ[ℤ] c)) :
          TranslationSpace B.i) +ᵥ y) := by
  let z := CocharacterUniformizer.cocharacterPoints k S c π
  rw [← hf, rationalPoints.map_comp_apply, rationalPoints.map_comp_apply, rationalPoints_map_innerIso,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  change (g * rationalPoints.map B.i (rationalPoints.map (CommGroupScheme.groupHom f) z) *
    g⁻¹) • g • B.apartmentMap y = _
  have hz : rationalPoints.map (CommGroupScheme.groupHom f) z =
      CocharacterUniformizer.cocharacterPoints k B.S (c ≫ f) π := by
    change rationalPoints.map (CommGroupScheme.groupHom f)
      (rationalPoints.map (CommGroupScheme.groupHom c) _) =
      rationalPoints.map (CommGroupScheme.groupHom (c ≫ f)) _
    rw [← rationalPoints.map_comp_apply]
    rfl
  rw [mul_smul, mul_smul, inv_smul_smul, hz, B.cocharacterPoints_smul_apartmentMap, hπ,
    cocharacterMapReal_tmul]
  rfl

/-- A chart automorphism transports the affine slice of a split torus to
the slice of the transported torus whenever each chart carries its torus
and the two base points correspond. -/
def ChartCocharacterActionStatement : Prop :=
  ∀ (gam : H ≅ H) (c : rationalPoints H) (e : B.Apartment ≃ᵃ[ℝ] B.Apartment)
    (Φ : Equiv.Perm B.ReducedBuilding),
    KPApartmentData.IsChartIso B.apartment B.apartment (rationalPoints.map gam.hom) c e Φ →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of k))) (i : S.toGrp ⟶ H)
      (g h : rationalPoints H) (f f' : S ⟶ B.S),
      CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom = i →
      CommGroupScheme.groupHom f' ≫ B.i ≫ (H.innerIso h).hom = i ≫ gam.hom →
      ∀ π : kˣ, IntegerValuation.order v π = 1 →
        ∀ x y : B.Apartment, Φ (B.translatedApartmentMap g x) = B.translatedApartmentMap h y →
        ∀ w : V S, Φ (B.translatedApartmentMap g
          ((Submodule.Quotient.mk (cocharacterMapReal f w) : TranslationSpace B.i) +ᵥ x)) =
          B.translatedApartmentMap h
            ((Submodule.Quotient.mk (cocharacterMapReal f' w) : TranslationSpace B.i) +ᵥ y)

set_option maxHeartbeats 1500000 in
/-- Transport the cocharacter-point translations and use interpolation to
pass from the cocharacter lattice to its real span. -/
theorem chartCocharacterAction : ChartCocharacterActionStatement B := by
  intro gam c e Φ hΦ S i g h f f' hf hf' π hπ x y hxy
  have hcov (s : rationalPoints H) (y : B.ReducedBuilding) :
      Φ (s • y) = rationalPoints.map gam.hom s • Φ y := by
    exact hΦ.smul_apply s y
  let L₁ : V S →ₗ[ℝ] TranslationSpace B.i := (rootAnnihilator B.i).mkQ.comp (cocharacterMapReal f)
  let L₂ : V S →ₗ[ℝ] TranslationSpace B.i := (rootAnnihilator B.i).mkQ.comp (cocharacterMapReal f')
  let p (w : V S) : B.Apartment := L₁ w +ᵥ x
  let q (w : V S) : B.Apartment := L₂ w +ᵥ y
  let E : Set (V S) := {w | Φ (B.translatedApartmentMap g (p w)) =
    B.translatedApartmentMap h (q w)}
  have h0 : 0 ∈ E := by
    change Φ (B.translatedApartmentMap g (L₁ 0 +ᵥ x)) =
      B.translatedApartmentMap h (L₂ 0 +ᵥ y)
    simpa only [map_zero, zero_vadd] using hxy
  have hlat : ∀ w ∈ E, ∀ b : cocharacterLattice S, w + (-1 : ℝ) ⊗ₜ[ℤ] b ∈ E := by
    intro w hw b
    let bπ := CocharacterUniformizer.cocharacterPoints k S b π
    let z := rationalPoints.map i bπ
    let z' := rationalPoints.map (i ≫ gam.hom) bπ
    have hmap : rationalPoints.map gam.hom z = z' := by
      change rationalPoints.map gam.hom (rationalPoints.map i
        bπ) = rationalPoints.map (i ≫ gam.hom) bπ
      rw [rationalPoints.map_comp_apply]
    have hp : z • B.translatedApartmentMap g (p w) =
        B.translatedApartmentMap g (p (w + (-1 : ℝ) ⊗ₜ[ℤ] b)) := by
      change rationalPoints.map i (CocharacterUniformizer.cocharacterPoints k S b π) •
        B.translatedApartmentMap g (p w) = _
      rw [B.cocharacterPoints_smul_translatedApartmentMap hf hπ]
      change B.translatedApartmentMap g (L₁ ((-1 : ℝ) ⊗ₜ[ℤ] b) +ᵥ (L₁ w +ᵥ x)) = _
      rw [vadd_vadd, add_comm, ← map_add]
    have hq : z' • B.translatedApartmentMap h (q w) =
        B.translatedApartmentMap h (q (w + (-1 : ℝ) ⊗ₜ[ℤ] b)) := by
      change rationalPoints.map (i ≫ gam.hom) (CocharacterUniformizer.cocharacterPoints k S b π) •
        B.translatedApartmentMap h (q w) = _
      rw [B.cocharacterPoints_smul_translatedApartmentMap hf' hπ]
      change B.translatedApartmentMap h (L₂ ((-1 : ℝ) ⊗ₜ[ℤ] b) +ᵥ (L₂ w +ᵥ y)) = _
      rw [vadd_vadd, add_comm, ← map_add]
    change Φ (B.translatedApartmentMap g (p (w + (-1 : ℝ) ⊗ₜ[ℤ] b))) =
      B.translatedApartmentMap h (q (w + (-1 : ℝ) ⊗ₜ[ℤ] b))
    rw [← hp, ← hq, hcov, hmap, hw]
  have hseg : ∀ w ∈ E, ∀ w' ∈ E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      w + t • (w' - w) ∈ E := by
    intro w hw w' hw' t ht0 ht1
    have hline (L : V S →ₗ[ℝ] TranslationSpace B.i) (z : B.Apartment) :
        AffineMap.lineMap (L w +ᵥ z) (L w' +ᵥ z) t = L (w + t • (w' - w)) +ᵥ z := by
      simp only [AffineMap.lineMap_apply, vadd_vsub_vadd_cancel_right,
        vadd_vadd, map_add, map_smul, map_sub, add_comm (L w)]
    change Φ (B.translatedApartmentMap g (L₁ (w + t • (w' - w)) +ᵥ x)) =
      B.translatedApartmentMap h (L₂ (w + t • (w' - w)) +ᵥ y)
    rw [← hline L₁ x, ← hline L₂ y]
    exact B.transported_lineMap_eq hΦ hw hw' ht0 ht1
  exact fun w => mem_of_latticeTranslate_of_segment h0 hlat hseg w

end Langlands.Geometry.Building.IntegerValuationBuildingData
