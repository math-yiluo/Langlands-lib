import Langlands.Endoscopy.Weighted.LieSplitting
import Langlands.Endoscopy.Weighted.OrbitBase
import Langlands.Endoscopy.Weighted.KostantNormalizationProof

/-! # The inverse splitting cocycle at a Kostant origin -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.LieSplitting
open GroupScheme Ngo StableOrbit TwistedConjugacy LocalDuality LieOrbitFactor

section Transport
variable {Γ S X A : Type*} [Group Γ] [TopologicalSpace Γ] [Group S] [MulDistribMulAction Γ S]
  [MulAction Γ X] [MulAction S X] [SMulDistribClass Γ S X] {x : MulAction.fixedPoints Γ X}
  [CommGroup A] [MulDistribMulAction Γ A] (p : LieSplitting S x A)

/-- A diagonalizer at the new origin with the prescribed correction word
cancels the inverse splitting class. The original transporter can be arbitrary. -/
theorem value_of_correction (u : Transporter S x) (C : S)
    (hC : C • (p.g • x.val) = u.val • x.val)
    (hm : ∀ σ : Γ, p.g * ((p.r σ).val * p.n σ) * p.g⁻¹ = C⁻¹ * (σ • C))
    (χ : LocallyConstantH1 Γ A →* ℂˣ) (L : ℂˣ) : (p.orbit χ L).value u = L := by
  let v : Transporter S x := ⟨C * p.g, by rw [mul_smul, hC]; exact u.property⟩
  have he : v.val • x.val = u.val • x.val := (mul_smul C p.g x.val).trans hC
  have hz : lcClass (p.atTransporter v) (p.atTransporter_lc v) = 1 := by
    apply Subtype.ext
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    funext σ
    have ht : (transporterCocycle S x v).val σ = p.raw σ := by
      apply Subtype.ext
      change (C * p.g)⁻¹ * (σ • (C * p.g)) = (p.r σ).val * p.n σ * (p.g⁻¹ * (σ • p.g))
      rw [smul_mul', mul_inv_rev, mul_assoc, ← mul_assoc C⁻¹, ← hm]
      group
    change (p.e (p.raw σ))⁻¹ * p.e ((transporterCocycle S x v).val σ) = 1
    rw [ht, inv_mul_cancel]
  apply Units.ext
  rw [← LieOrbitFactor.factor_smul, ← he, LieOrbitFactor.factor_smul, value, hz, map_one, mul_one]

end Transport

universe u v w
variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {S : Type v} [Group S] [MulDistribMulAction (K ≃ₐ[F] K) S]
  {X : Type w} [MulAction (K ≃ₐ[F] K) X] [MulAction S X] [SMulDistribClass (K ≃ₐ[F] K) S X]
  {x : MulAction.fixedPoints (K ≃ₐ[F] K) X}
  (p : LieSplitting S x (affinePoints T.toGrp (CommAlgCat.of F K))) (a : Transporter S x)

/-- Split coordinates for the two parts of the splitting. The torus term
uses the Cartan root values, and the normalizer term uses one reduced word
for each Galois transition. -/
structure KostantData where
  G : GroupScheme (Spec (CommRingCat.of K))
  [affine : IsAffineHom G.X.hom]
  pin : SplitPinning G
  good : GoodCharacteristic K pin.base
  z : RegularCartan pin
  chart : KostantChart (K ≃ₐ[F] K) S X z
  diagonal : chart.lie (p.g • x.val) = z.vector
  kostant : IsKostantValue pin z.vector (chart.lie (a.val • x.val))
  c : pin.base.support → ℤ
  principal : IsPrincipalExpansion pin c
  roots : KostantRootMaps pin c
  torus : ∀ σ : K ≃ₐ[F] K, ∀ w,
    IsCartanTranslate z w (chart.lie (σ • chart.lie.symm z.vector)) →
      chart.group (p.g * (p.r σ).val * p.g⁻¹) = cartanCorrection pin z w
  word : ∀ σ : K ≃ₐ[F] K, ∀ w,
    IsCartanTranslate z w (chart.lie (σ • chart.lie.symm z.vector)) →
      ∃ L, IsReducedSimpleWord pin w L ∧ chart.group (p.g * p.n σ * p.g⁻¹) = (L.map roots.simpleLift).prod

namespace KostantData
attribute [instance] affine
variable {p a} (D : p.KostantData a)

include D in
theorem value (ht : IsTorus T.toGrp)
    (χ : TorusH1 F K T →* ℂˣ) (L : ℂˣ) : (p.orbit χ L).value a = L := by
  let d := (p.orbit χ L).rebase a
  obtain ⟨m, _, hcorr, C, hC, hm, _⟩ :=
    (kostantNormalization F K T ht D.G D.pin D.good S X (newBase a) d.h d.e d.he
      D.z D.chart D.kostant).2 D.c D.principal D.roots
  refine p.value_of_correction a C ?_ ?_ χ L
  · rw [show p.g • x.val = D.chart.lie.symm D.z.vector from
      (D.chart.lie.eq_symm_apply).mpr D.diagonal]
    exact hC
  intro σ
  obtain ⟨⟨w, hw, _⟩, hall⟩ := hcorr σ
  obtain ⟨l, hl, hw'⟩ := D.word σ w hw
  apply D.chart.group.injective
  rw [← hm, (hall w hw).2 l hl, KostantRootMaps.correction, ← D.torus σ w hw, ← hw', ← map_mul]
  congr 1
  group

end KostantData
end Langlands.Endoscopy.Weighted.LieSplitting
