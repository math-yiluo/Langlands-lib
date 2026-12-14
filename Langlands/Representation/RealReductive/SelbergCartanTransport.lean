import Langlands.Representation.RealReductive.CartanCentralLeviCover
import Langlands.Representation.RealReductive.CartanConjugationFormula
import Langlands.Representation.RealReductive.ConstantTerm
import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.RegularCartanIncidence
import Langlands.Representation.RealReductive.ZeroGroupLieAlgebra
import Langlands.TraceFormula.TwistedOrbitalConjugation

/-! # Transport of orbital vanishing and the noncentral split direction -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula RealReductiveGroup
open scoped Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- Conjugate the element, transporting its centralizer and quotient measures together. -/
theorem orbitalIntegralOn_eq_zero_of_conj (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (γ x : R.zeroGroup) (f : R.zeroGroup → ℂ)
    (hv : ∀ m : OrbitalMeasureData μ (x * γ * x⁻¹), orbitalIntegralOn m f = 0)
    (m : OrbitalMeasureData μ γ) : orbitalIntegralOn m f = 0 := by
  let := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace_zeroGroup
  let θ := MonoidHom.id R.zeroGroup
  let e := twistedCentralizerConj θ x⁻¹ γ
  let q := twistedQuotientConj θ x⁻¹ γ
  have he : twistedConj θ x⁻¹ γ = x * γ * x⁻¹ := by simp [twistedConj, θ]
  rw [← he] at hv
  let := m.haar
  let := m.rightInvariant
  let m' : OrbitalMeasureData μ (twistedConj θ x⁻¹ γ) := {
    centralizer := m.centralizer.map e
    haar := e.isHaarMeasure_map (μ := m.centralizer)
    rightInvariant := map_twistedCentralizerConj_isMulRightInvariant θ x⁻¹ γ m.centralizer
    quotient := m.quotient.map q
    compatible := isCompatible_twistedQuotientConj θ x⁻¹ γ m.centralizer μ m.quotient m.compatible }
  exact (twistedOrbitalIntegral_twistedQuotientConj θ x⁻¹ γ m.quotient f).symm.trans (hv m')

/-- Non-ellipticity is preserved by conjugation inside the zero group. -/
theorem not_isEllipticRegular_conj (x : R.zeroGroup) {γ : G}
    (hn : ¬ R.IsEllipticRegular γ) : ¬ R.IsEllipticRegular ((x : G) * γ * (x : G)⁻¹) := by
  intro h
  refine hn ⟨(R.isRegular_conjugate_iff _ _).mp h.1, ?_⟩
  let C (a : G) := ((Subgroup.centralizer ({a} : Set G) ⊓ R.zeroGroup : Subgroup G) : Set G)
  let e := MulAut.conj (x : G)
  have he (y : G) : e y ∈ C (e γ) ↔ y ∈ C γ := by
    change e y ∈ Subgroup.centralizer {e γ} ∧ e y ∈ R.zeroGroup ↔
      y ∈ Subgroup.centralizer {γ} ∧ y ∈ R.zeroGroup
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff,
      ← map_mul, ← map_mul, e.injective.eq_iff]
    have he' : e y ∈ R.zeroGroup ↔ y ∈ R.zeroGroup := by
      change (x : G) * y * (x : G)⁻¹ ∈ R.zeroGroup ↔ _
      rw [R.zeroGroup.mul_mem_cancel_right (R.zeroGroup.inv_mem x.property),
        R.zeroGroup.mul_mem_cancel_left x.property]
    rw [he']
  have heq : C γ = e.symm '' C (e γ) := by
    ext y
    exact ⟨fun hy => ⟨e y, (he y).mpr hy, e.symm_apply_apply _⟩, by
      rintro ⟨z,hz,rfl⟩; exact (he _).mp (by rwa [e.apply_symm_apply])⟩
  change IsCompact (C γ)
  rw [heq]
  have hc : Continuous e.symm := by
    change Continuous (fun y : G => (x : G)⁻¹ * y * x)
    fun_prop
  exact h.2.image hc

/-- For an adapted non-elliptic Cartan, projection off the split center supplies a
nonzero vector in the split zero part. -/
theorem ParabolicPair.exists_nonzero_splitZeroPart (P : ParabolicPair R)
    {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hs : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (hn : ¬ R.IsEllipticCartan 𝔥) : ∃ H : P.splitZeroPart, H ≠ 0 := by
  by_contra! h
  apply hn
  apply P.isEllipticCartan_of_splitLiePart_eq h𝔥 hs
  refine le_antisymm ?_ P.lieSplitComponent_le_splitLiePart
  intro X hx
  let Y := X - (R.lieSplitProjection X : R.lieAlgebra)
  have hy : Y ∈ P.splitLiePart := P.splitLiePart.sub_mem hx
    (P.lieSplitComponent_le_splitLiePart (R.lieSplitProjection X).property)
  let H : P.splitZeroPart := ⟨⟨Y,hy⟩,R.sub_lieSplitProjection_mem_lieZeroGroup X⟩
  have h0 : Y = 0 := Subtype.ext (congrArg (fun Z : P.splitZeroPart => ((Z : P.splitPart) : A)) (h H))
  rw [show X = (R.lieSplitProjection X : R.lieAlgebra) from sub_eq_zero.mp h0]
  exact (R.lieSplitProjection X).property

end Langlands.RealReductive
