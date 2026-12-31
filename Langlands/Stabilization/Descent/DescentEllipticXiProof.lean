import Langlands.Stabilization.Descent.DescentEllipticXi

/-! # Comparison of the component maps by inversion -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients TwistedElliptic DescentRationalXi
open GroupScheme.GaloisPointComparison GroupScheme.IdentityComponent

namespace DescentEllipticXi

variable {F : Type} [Field F] (Z : GroupScheme (Spec (CommRingCat.of F)))
  [Smooth Z.X.hom] [IsAffineHom Z.X.hom]

local instance normal : (Components.identityPoints Z F).Normal where
  conj_mem x hx g :=
    isNormal_range_identityComponentι Z _ g x (Subgroup.mem_top g) hx

private theorem rational_range : (rationalIdentitySubgroup Z).map
    (rationalCoeffEquiv F Z).toMonoidHom = Components.identityPoints Z F := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨b, rfl⟩ := (mem_rationalIdentitySubgroup Z r).mp hr
    exact ⟨rationalCoeffEquiv F (identityComponent Z) b,
      (rationalCoeffEquiv_map F (identityComponentι Z) b).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨b, rfl⟩ := (rationalCoeffEquiv F (identityComponent Z)).surjective y
    exact ⟨rationalPoints.map (identityComponentι Z) b, ⟨b, rfl⟩,
      rationalCoeffEquiv_map F (identityComponentι Z) b⟩

private def rational : RationalComponentQuotient Z ≃ Components.Image Z F :=
  (QuotientGroup.congr (rationalIdentitySubgroup Z) (Components.identityPoints Z F)
    (rationalCoeffEquiv F Z) (rational_range Z)).toEquiv.trans
      (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm

private abbrev Fixed :=
  {c : Geom Z ⧸ Components.identityPoints Z (AlgebraicClosure F) //
    ∀ g : Geom Z, QuotientGroup.mk g = c → ∀ σ : Gal F, QuotientGroup.mk (σ • g) = c}

private def invert : (Geom Z ⧸ Components.identityPoints Z (AlgebraicClosure F)) ≃
    Components.Image Z (AlgebraicClosure F) :=
  (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm

private theorem invert_mk (x : Geom Z) : invert Z (QuotientGroup.mk x) = Quotient.mk _ x⁻¹ := rfl

private def fixed : Fixed Z ≃ Components.Fixed Z F := by
  refine (invert Z).subtypeEquiv fun c => ⟨?_, ?_⟩
  · intro h y hy σ
    obtain ⟨x, rfl⟩ := inv_surjective y
    rw [← invert_mk, (invert Z).injective.eq_iff] at hy
    change Quotient.mk _ (σ • x⁻¹) = invert Z c
    rw [smul_inv', ← invert_mk, h x hy σ]
  · intro h x hx σ
    have hy := h x⁻¹ ((invert_mk Z x).symm.trans (congrArg _ hx)) σ
    change Quotient.mk _ (σ • x⁻¹) = invert Z c at hy
    rw [smul_inv', ← invert_mk] at hy
    exact (invert Z).injective hy

private theorem extension (r : rationalPoints Z) (c : Fixed Z) :
    QuotientGroup.mk (geometricPoint r) = c.val ↔
      Components.toFixed Z F (rational Z (rationalComponentProjection Z r)) = fixed Z c := by
  rw [← (invert Z).injective.eq_iff, invert_mk, Subtype.ext_iff]
  change _ ↔ (Quotient.mk _ (Components.closureExtension Z F (rationalCoeffEquiv F Z r)⁻¹) :
    Components.Image Z (AlgebraicClosure F)) = invert Z c.val
  rw [map_inv]
  rfl

end DescentEllipticXi

open DescentEllipticXi
attribute [local instance] Input.fullGroupSmooth Input.fullGroupAffine

set_option maxHeartbeats 600000 in
/-- Inversion matches both component maps. Under the arithmetic formula, the
ratio of rational to fixed orders is the reciprocal of the pointed kernel order. -/
theorem descentEllipticXi : DescentEllipticXiStatement := by
  constructor
  · intro F _ _ V A a
    let Z := Input.fullGroup (A := A) a
    refine ⟨Finite.of_equiv _ (fixed Z).symm, rational Z, fixed Z, fun r => rfl,
      ?_, extension Z⟩
    intro c g hg
    change invert Z c.val = Quotient.mk _ g⁻¹
    rw [← hg, invert_mk]
  · intro hd F _ _ V A a
    let Z := Input.fullGroup (A := A) a
    let n := Components.orders Z F
    let K := Obstructions (A := A) a
    have hb := Components.orders_bounds Z F
    have hm : n.2 = Nat.card (Input.FixedXi (A := A) a) := Nat.card_congr (fixed Z).symm
    have he : n.2 = Nat.card K * n.1 := hm.trans
      ((hd (A := A) a).2.1.trans (congrArg (Nat.card K * ·) (Nat.card_congr (rational Z))))
    have hp : 0 < n.1 := hb.1
    have hk : 0 < Nat.card K := Nat.pos_of_ne_zero fun h => by
      rw [h, zero_mul] at he
      exact (hb.1.trans_le hb.2).ne he.symm
    have hs : Function.Surjective (Components.toFixed Z F) ↔ Nat.card K = 1 := by
      have hi := Components.toFixed_injective Z F
      constructor
      · intro h
        have e : n.1 = n.2 := Nat.card_eq_of_bijective _ ⟨hi, h⟩
        exact Nat.eq_of_mul_eq_mul_right hp (he.symm.trans (e.symm.trans (one_mul _).symm))
      · intro h
        have e : n.2 = n.1 := by rw [he, h, one_mul]
        exact ((Nat.bijective_iff_injective_and_card _).mpr ⟨hi, e.symm⟩).2
    refine ⟨(Nat.card_pos_iff.mp hk).2, hm, he, ?_, ?_, ?_⟩
    · change (n.1 : ℚ) / n.2 = (Nat.card K : ℚ)⁻¹
      rw [he, Nat.cast_mul]
      have hq : (n.1 : ℚ) ≠ 0 := by positivity
      field_simp
    · exact hs.trans (Nat.card_eq_one_iff_unique.trans
        ⟨And.left, fun h => ⟨h, (Nat.card_pos_iff.mp hk).1⟩⟩)
    · rw [← hm, he, hs]
      constructor
      · intro h
        exact ⟨Nat.eq_one_of_dvd_one ⟨_, h.symm.trans (mul_comm _ _)⟩,
          Nat.eq_one_of_dvd_one ⟨_, h.symm⟩⟩
      · rintro ⟨e, k⟩
        rw [k, one_mul, e]

end Langlands.Stabilization.Descent
