import Langlands.Endoscopy.Rigid.TransferFactor

/-! # Inverting the refined endoscopic element in (5.1)

Replacing `ṡ` by `ṡ⁻¹` replaces the pairing term `b = ⟨inv(δ, δ'), ṡ_{γ,δ}⟩` of (5.1) by `b⁻¹`,
with the same choice of all other data. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

omit [IsSepClosure F K] in
/-- The transport `ṡ ↦ ṡ_S` of `IsTransportedRefinement` commutes with inversion. -/
theorem IsTransportedRefinement.inv {XH : ReductiveObject F} [IsAffineHom XH.Gbar.X.hom]
    {hXH : XH.IsValid K} {s : ReductiveDualPlus hXH} {XS : TorusObject F}
    {jbar : XS.Sbar.toGrp ⟶ XH.Gbar} {sS : TorusDualPlus (K := K) XS}
    (h : IsTransportedRefinement hXH s XS jbar sS) :
    IsTransportedRefinement hXH s⁻¹ XS jbar sS⁻¹ := by
  obtain ⟨p, hp, hs⟩ := h
  exact ⟨p, hp, fun ν => by simp only [MonoidHom.inv_apply, hs ν]⟩

/-- The torus pairing is multiplicative in the character: `⟨x, ṡ⁻¹⟩ = ⟨x, ṡ⟩⁻¹`. -/
theorem torusPairing_inv {W : UExtension F K} (iotaT : TorusFamily W) (X : TorusObject F)
    (hX : X.IsValid K) (x : SchemeRigidH1 W X.z) (s : TorusDualPlus (K := K) X) :
    torusPairing iotaT X hX x s⁻¹ = (torusPairing iotaT X hX x s)⁻¹ := rfl

variable [IsGalois F K] {W : UExtension F K}

/-- If `(a, b)` are terms of (5.1) for `ṡ`, then `(a, b⁻¹)` are terms of (5.1) for `ṡ⁻¹`, with the
same data. -/
theorem IsRigidFactorTerms.inv {iotaT : TorusFamily W}
    {hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i)}
    {XG : ReductiveObject F} [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    {hXG : XG.IsValid K} {dG : GaloisPinningData F K XG.G}
    {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] {hXH : XH.IsValid K} {dH : GaloisPinningData F K XH.G}
    {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {s : ReductiveDualPlus hXH} {t : RigidInnerTwist W XG.G XG.z}
    {Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ}
    {gH : affinePoints XH.G (CommAlgCat.of F F)} {δ' : t.target.affinePoints (CommAlgCat.of F F)}
    {a : ℂ} {b : ℂˣ}
    (h : IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' a b) :
    IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s⁻¹ t Δ gH δ' a b⁻¹ := by
  obtain ⟨δ, δK, d, XS, hXS, ζS, iS, TH, iH, f, δH, κ, hκσ, hκZ, c, jbar, sS, h1, h2, h3, h4,
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ha, hb⟩ := h
  exact ⟨δ, δK, d, XS, hXS, ζS, iS, TH, iH, f, δH, κ, hκσ, hκZ, c, jbar, sS⁻¹, h1, h2, h3, h4,
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14.inv, ha, by rw [hb, torusPairing_inv]⟩

/-- **Values of (5.1) for `ṡ⁻¹`.** Suppose every pairing term `b` of (5.1) for `ṡ` satisfies
`b² = 1` under a condition `P` and `b² = -1` under `¬P`. Then a value `v` of (5.1) for `ṡ` is a
value for `ṡ⁻¹` under `P`, and `-v` is a value for `ṡ⁻¹` under `¬P`. -/
theorem isRigidFactorValue_inv_of_sq {iotaT : TorusFamily W}
    {hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i)}
    {XG : ReductiveObject F} [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    {hXG : XG.IsValid K} {dG : GaloisPinningData F K XG.G}
    {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] {hXH : XH.IsValid K} {dH : GaloisPinningData F K XH.G}
    {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {s : ReductiveDualPlus hXH} {t : RigidInnerTwist W XG.G XG.z}
    {Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ}
    {gH : affinePoints XH.G (CommAlgCat.of F F)} {δ' : t.target.affinePoints (CommAlgCat.of F F)}
    {P : Prop}
    (hterms : ∀ (a : ℂ) (b : ℂˣ),
      IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' a b →
        (P → b ^ 2 = 1) ∧ (¬P → b ^ 2 = -1))
    {v : ℂ} (hv : IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' v) :
    (P → IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s⁻¹ t Δ gH δ' v) ∧
      (¬P → IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s⁻¹ t Δ gH δ' (-v)) := by
  obtain ⟨a, b, hab, rfl⟩ := hv
  have hsq := hterms a b hab
  refine ⟨fun hP => ⟨a, b⁻¹, hab.inv, ?_⟩, fun hP => ⟨a, b⁻¹, hab.inv, ?_⟩⟩
  · have hb : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by rw [← pow_two, hsq.1 hP])
    rw [inv_inv, hb]
  · have hb : b⁻¹ = -b := inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← pow_two, hsq.2 hP, neg_neg])
    rw [inv_inv, hb, Units.val_neg, mul_neg, neg_neg]

end Langlands.Endoscopy.Rigid
