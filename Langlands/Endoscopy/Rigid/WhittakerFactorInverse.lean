import Langlands.Endoscopy.Rigid.SL2PairingInverse

/-! # The factor (5.10) for `ṡ` is the factor (5.1) for `ṡ⁻¹` (Kaletha 2016, §5.4)

The terms of `IsRigidFactorTerms` for the refined element `ṡ` are, up to inverting the pairing
term, the terms for `ṡ⁻¹`. The transported refinement of `ṡ⁻¹` is `ṡ_S⁻¹`, and
`⟨c, ṡ_S⁻¹⟩ = ⟨c, ṡ_S⟩⁻¹`. Hence the values of (5.10) (`IsRigidFactorValue'`) for `ṡ` are the
values of (5.1) (`IsRigidFactorValue`) for `ṡ⁻¹`, and conversely. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

omit [IsSepClosure F K] in
/-- Inversion in `Z(Ĥ̄)⁺` satisfies `(ṡ⁻¹)⁻¹ = ṡ`. -/
theorem ReductiveDualPlus.inv_inv {XH : ReductiveObject F} {hXH : XH.IsValid K}
    (s : ReductiveDualPlus hXH) : s⁻¹⁻¹ = s :=
  MonoidHom.ext fun x => by rw [MonoidHom.inv_apply, MonoidHom.inv_apply, _root_.inv_inv]

variable [IsGalois F K] {W : UExtension F K} {iotaT : TorusFamily W}
  {hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i)}
  {XG : ReductiveObject F} [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
  {hXG : XG.IsValid K} {dG : GaloisPinningData F K XG.G}
  {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
  [IsAffineHom XH.Gbar.X.hom] {hXH : XH.IsValid K} {dH : GaloisPinningData F K XH.G}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ}
  {gH : affinePoints XH.G (CommAlgCat.of F F)}

/-- The terms of (5.1) for `ṡ⁻¹` are the terms for `ṡ` with the pairing term inverted. -/
theorem isRigidFactorTerms_inv_iff {s : ReductiveDualPlus hXH}
    {t : RigidInnerTwist W XG.G XG.z} {δ' : t.target.affinePoints (CommAlgCat.of F F)}
    {a : ℂ} {b : ℂˣ} :
    IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s⁻¹ t Δ gH δ' a b ↔
      IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' a b⁻¹ := by
  constructor
  · intro h
    have h' := h.inv
    rwa [ReductiveDualPlus.inv_inv] at h'
  · intro h
    simpa only [_root_.inv_inv] using h.inv

/-- (5.10) for `ṡ` is (5.1) for `ṡ⁻¹`. A number `v` is a value of (5.10) for `ṡ` at `(γ, δ')` if and only
if it is a value of (5.1) for `ṡ⁻¹` at `(γ, δ')`. -/
theorem isRigidFactorValue'_iff_inv {s : ReductiveDualPlus hXH}
    {t : RigidInnerTwist W XG.G XG.z} {δ' : t.target.affinePoints (CommAlgCat.of F F)}
    {v : ℂ} :
    IsRigidFactorValue' iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' v ↔
      IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s⁻¹ t Δ gH δ' v := by
  constructor
  · rintro ⟨a, b, h, rfl⟩
    exact ⟨a, b⁻¹, h.inv, by rw [inv_inv]⟩
  · rintro ⟨a, b, h, rfl⟩
    exact ⟨a, b⁻¹, isRigidFactorTerms_inv_iff.mp h, rfl⟩

/-- (5.1) for `ṡ` is (5.10) for `ṡ⁻¹`. -/
theorem isRigidFactorValue_iff_inv {s : ReductiveDualPlus hXH}
    {t : RigidInnerTwist W XG.G XG.z} {δ' : t.target.affinePoints (CommAlgCat.of F F)}
    {v : ℂ} :
    IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' v ↔
      IsRigidFactorValue' iotaT hsurj XG hXG dG XH hXH dH ℓ s⁻¹ t Δ gH δ' v := by
  rw [isRigidFactorValue'_iff_inv, ReductiveDualPlus.inv_inv]

/-- `IsRigidStableFactor` for `ṡ⁻¹` says that every value of (5.10) for `ṡ` and the trivial
rigid inner twist at `(γ, δ₀)` is `Δ(γ, δ₀)`. -/
theorem isRigidStableFactor_inv_iff {s : ReductiveDualPlus hXH} :
    IsRigidStableFactor iotaT hsurj XG hXG dG XH hXH dH ℓ s⁻¹ Δ ↔
      ∀ (gH : affinePoints XH.G (CommAlgCat.of F F))
        (δ₀ : affinePoints XG.G (CommAlgCat.of F F)) (v : ℂ),
        IsRigidFactorValue' iotaT hsurj XG hXG dG XH hXH dH ℓ s
          (RigidInnerTwist.trivial W XG.G XG.z) Δ gH δ₀ v → v = Δ gH δ₀ := by
  exact ⟨fun h gH δ₀ v hv => h gH δ₀ v (isRigidFactorValue'_iff_inv.mp hv),
    fun h gH δ₀ v hv => h gH δ₀ v (isRigidFactorValue'_iff_inv.mpr hv)⟩

end Langlands.Endoscopy.Rigid
