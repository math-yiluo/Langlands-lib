import Langlands.Endoscopy.Weighted.ArithmeticTorusExplicit
import Langlands.GroupScheme.GaloisPointTransitivity

/-! # Decomposition of the normalized torus cocycle along the carry correction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
namespace ArithmeticComparison

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.MonoidalCategory TensorProduct
open ValuativeRel LocalGalois.Separable Geometry.Building Geometry.Building.Kottwitz
open LocalDuality StableOrbit TwistedConjugacy Ngo.Counting Representation
open ClassFieldTheory.Local TorusPointsTensorGalois ArithmeticTorusCochain

universe u
set_option backward.isDefEq.respectTransparency false

section Units

variable (F L : Type u) [Field F] [Field L] [Algebra F L]

/-- The Galois action on `Additive Lˣ`, as a representation over the lifted integers. -/
def unitsGaloisRep : Representation (ULift.{u} ℤ) Gal(L/F) (Additive Lˣ) where
  toFun h := unitsGaloisLinear F L h
  map_one' := by
    apply LinearMap.ext
    intro v
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    rfl

theorem unitsGaloisRep_apply (h : Gal(L/F)) (v : Additive Lˣ) :
    unitsGaloisRep F L h v = Additive.ofMul (Units.map h.toMonoidHom v.toMul) := rfl

end Units

section Decomposition

variable (F E L : Type u) [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L] [Algebra E L]
  [IsScalarTower F E L] [Normal F E] [Fintype Gal(E/F)]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (x : cocharacterLattice (baseChanged F E T))

/-- A `2`-cochain of `Gal(E/F)` with values in `E^×`, pushed to `L^×`. -/
def inflatedCochain (a : Gal(E/F) × Gal(E/F) → Additive Eˣ) (g₁ g₂ : Gal(E/F)) :
    Additive Lˣ :=
  Additive.ofMul (Units.map (algebraMap E L).toMonoidHom (a (g₁, g₂)).toMul)

/-- The point of the inflated cochain, rewritten through the carry correction. -/
theorem permutationPoint_shifted_decomp [IsAffine T.X.left] [Normal F L]
    (hL : IsSplitTorus (baseChanged F L T).toGrp) {u₀ : Eˣ} (hu₀ : ¬IsOfFinOrder u₀)
    (hx : ∑ r : Gal(E/F), cocharacterLattice.galoisRepresentation F E T r x = 0)
    {n : ℕ} [NeZero n] (χ : Gal(L/F) →* Multiplicative (ZMod n))
    (a' : Gal(E/F) → Gal(E/F) → Additive Lˣ) (β : Gal(L/F) → Additive Lˣ) (h : Gal(L/F)) :
    permutationPoint F E L T x
        (fun r => a' (AlgEquiv.restrictNormalHom E h) ((AlgEquiv.restrictNormalHom E h)⁻¹ * r)) =
      permutationPoint F E L T x
          (corrected (unitsGaloisRep F L) (AlgEquiv.restrictNormalHom E) χ a' β h) *
        GaloisPoint.conjugate F L T.toGrp h
          (permutationPoint F E L T x (corr (AlgEquiv.restrictNormalHom E) χ a' β)) *
        (permutationPoint F E L T x (corr (AlgEquiv.restrictNormalHom E) χ a' β))⁻¹ := by
  have e : (fun r => a' (AlgEquiv.restrictNormalHom E h)
      ((AlgEquiv.restrictNormalHom E h)⁻¹ * r)) =
      corrected (unitsGaloisRep F L) (AlgEquiv.restrictNormalHom E) χ a' β h +
        ((fun r => Additive.ofMul (Units.map h.toMonoidHom
          (corr (AlgEquiv.restrictNormalHom E) χ a' β
            ((AlgEquiv.restrictNormalHom E h)⁻¹ * r)).toMul)) -
          corr (AlgEquiv.restrictNormalHom E) χ a' β) + fun _ => β h := by
    funext r
    simp only [Pi.add_apply, Pi.sub_apply, corrected, shifted, unitsGaloisRep_apply]
    abel
  rw [e, permutationPoint_add, permutationPoint_add, permutationPoint_sub,
    permutationPoint_const F E L T x hx, mul_one, permutationPoint_conj F E L T x hL hu₀ h,
    mul_assoc]

omit [Fintype Gal(E/F)] in
/-- Pushing to `L^×` commutes with the Galois action, read through restriction to `E`. -/
theorem unitsGaloisRep_inflation [Normal F L] (h : Gal(L/F)) (v : Additive Eˣ) :
    unitsGaloisRep F L h (Additive.ofMul (Units.map (algebraMap E L).toMonoidHom v.toMul)) =
      Additive.ofMul (Units.map (algebraMap E L).toMonoidHom
        ((unitsRepresentation F E).ρ (AlgEquiv.restrictNormalHom E h) v).toMul) := by
  rw [unitsGaloisRep_apply, unitsRepresentation_ρ_eq_map F E]
  congr 1
  apply Units.ext
  exact (AlgEquiv.restrictNormal_commutes h E (v.toMul : E)).symm

omit [Fintype Gal(E/F)] in
/-- The inflated cochain of a `2`-cocycle satisfies the cocycle identity along restriction. -/
theorem inflatedCochain_cocycle [Normal F L]
    (a : groupCohomology.cocycles₂ (unitsRepresentation F E)) (h₁ h₂ h₃ : Gal(L/F)) :
    unitsGaloisRep F L h₁ (inflatedCochain F E L a (AlgEquiv.restrictNormalHom E h₂)
        (AlgEquiv.restrictNormalHom E h₃)) -
      inflatedCochain F E L a (AlgEquiv.restrictNormalHom E (h₁ * h₂))
        (AlgEquiv.restrictNormalHom E h₃) +
      inflatedCochain F E L a (AlgEquiv.restrictNormalHom E h₁)
        (AlgEquiv.restrictNormalHom E (h₂ * h₃)) -
      inflatedCochain F E L a (AlgEquiv.restrictNormalHom E h₁)
        (AlgEquiv.restrictNormalHom E h₂) = 0 := by
  have hc := (groupCohomology.mem_cocycles₂_iff (A := unitsRepresentation F E) ⇑a).1 a.2
    (AlgEquiv.restrictNormalHom E h₁) (AlgEquiv.restrictNormalHom E h₂)
    (AlgEquiv.restrictNormalHom E h₃)
  let incl : Additive Eˣ →+ Additive Lˣ := (Units.map (algebraMap E L).toMonoidHom).toAdditive
  simp only [inflatedCochain, map_mul]
  rw [unitsGaloisRep_inflation]
  change incl _ - incl _ + incl _ - incl _ = 0
  rw [← map_sub, ← map_add, ← map_sub]
  convert map_zero incl using 2
  rw [show ∀ p q r s : Additive Eˣ, p - q + r - s = (p + r) - (q + s) from fun _ _ _ _ => by abel,
    hc, sub_self]

end Decomposition

section Extension

variable (F E L K : Type u) [Field F] [Field E] [Field L] [Field K] [Algebra F E] [Algebra F L]
  [Algebra E L] [Algebra F K] [Algebra E K] [Algebra L K] [IsScalarTower F E L]
  [IsScalarTower F E K] [IsScalarTower F L K] [IsScalarTower E L K] [Normal F E] [Normal F L]

/-- Restricting to `L` and then to `E` is restricting to `E`. -/
theorem restrictNormal_tower (σ : K ≃ₐ[F] K) :
    (σ.restrictNormal L).restrictNormal E = σ.restrictNormal E := by
  ext v
  apply (algebraMap E K).injective
  rw [AlgEquiv.restrictNormal_commutes, IsScalarTower.algebraMap_apply E L K,
    IsScalarTower.algebraMap_apply E L K, AlgEquiv.restrictNormal_commutes,
    AlgEquiv.restrictNormal_commutes]

variable [Fintype Gal(E/F)] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (x : cocharacterLattice (baseChanged F E T))

/-- The explicit cocycle of a normalized `2`-cocycle, extended to `K`, splits as the point of
the corrected cochain times the coboundary of the point of the correction. -/
theorem relativeExtend_normZeroCochain_decomp [IsAffine T.X.left]
    (hL : IsSplitTorus (baseChanged F L T).toGrp) {u₀ : Eˣ} (hu₀ : ¬IsOfFinOrder u₀)
    (hx : ∑ r : Gal(E/F), cocharacterLattice.galoisRepresentation F E T r x = 0)
    {n : ℕ} [NeZero n] (χ : Gal(L/F) →* Multiplicative (ZMod n))
    (a : groupCohomology.cocycles₂ (unitsRepresentation F E)) (β : Gal(L/F) → Additive Lˣ)
    (σ : K ≃ₐ[F] K) :
    GaloisPoint.relativeExtend F E K T.toGrp (coefficientEvaluation F E T
        (Tate.normZeroCochain (unitsRepresentation F E) (latticeRepresentation F E T) a x
          (σ.restrictNormal E))).toMul =
      GaloisPoint.relativeExtend F L K T.toGrp (permutationPoint F E L T x
          (corrected (unitsGaloisRep F L) (AlgEquiv.restrictNormalHom E) χ
            (inflatedCochain F E L a) β (σ.restrictNormal L))) *
        GaloisPoint.conjugate F K T.toGrp σ (GaloisPoint.relativeExtend F L K T.toGrp
          (permutationPoint F E L T x
            (corr (AlgEquiv.restrictNormalHom E) χ (inflatedCochain F E L a) β))) *
        (GaloisPoint.relativeExtend F L K T.toGrp (permutationPoint F E L T x
          (corr (AlgEquiv.restrictNormalHom E) χ (inflatedCochain F E L a) β)))⁻¹ := by
  rw [relativeExtend_normZeroCochain F E L T x K a, ← restrictNormal_tower F E L K σ]
  have e := permutationPoint_shifted_decomp F E L T x hL hu₀ hx χ (inflatedCochain F E L a) β
    (σ.restrictNormal L)
  change GaloisPoint.relativeExtend F L K T.toGrp (permutationPoint F E L T x
      (fun r => inflatedCochain F E L a (AlgEquiv.restrictNormalHom E (σ.restrictNormal L))
        ((AlgEquiv.restrictNormalHom E (σ.restrictNormal L))⁻¹ * r))) = _
  rw [e, map_mul, map_mul, map_inv, GaloisPoint.relativeExtend_conjugate]

end Extension

end ArithmeticComparison
end Langlands.Endoscopy.Weighted
