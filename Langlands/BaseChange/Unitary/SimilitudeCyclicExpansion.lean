import Langlands.BaseChange.Unitary.SimilitudeElementaryVanishing
import Langlands.BaseChange.Unitary.SimilitudeSphericalTraceReplacement
import Langlands.BaseChange.TwistedCharacter.CyclicRestrictionVanishingProof

/-! # The trace expansion for representations of the upper cyclic extension -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

open PrincipalSeries MeasureTheory HarmonicAnalysis SemidirectProduct
open PrincipalSeries.CyclicBorelAction.NormComparison

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The distinguished operator of a representation of the upper cyclic extension,
viewed as an intertwiner of its restriction. -/
noncomputable def _root_.Langlands.BaseChange.Unitary.PrincipalSeries.CyclicBorelAction.restrictionGenerator {G : Type*} [Group G] [TopologicalSpace G]
    {B : BorelData G} (σ : CyclicBorelAction B) [NeZero σ.degree]
    (ρ : Representation ℂ (G ⋊[cyclicPowerHom σ.automorphism σ.period] CyclicComponent σ.degree) V) :
    σ.Generator (ρ.comp inl) := by
  let t : G ⋊[cyclicPowerHom σ.automorphism σ.period] CyclicComponent σ.degree := inr (cyclicGenerator σ.degree)
  refine ⟨LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ V (ρ.asGroupHom t), ?_, ?_⟩
  · intro g v
    have he : t * inl g = inl (σ.automorphism g) * t := by
      apply SemidirectProduct.ext
      · change 1 * cyclicPowerHom σ.automorphism σ.period (cyclicGenerator σ.degree) g =
          σ.automorphism g * cyclicPowerHom σ.automorphism σ.period 1 1
        rw [cyclicPowerHom_generator, one_mul, map_one (cyclicPowerHom _ _), MulAut.one_apply, mul_one]
      · change cyclicGenerator σ.degree * 1 = 1 * cyclicGenerator σ.degree
        rw [one_mul, mul_one]
    change (ρ t * ρ (inl g)) v = (ρ (inl (σ.automorphism g)) * ρ t) v
    rw [← map_mul, ← map_mul, he]
  · have he : cyclicGenerator σ.degree ^ σ.degree = 1 := by
      apply Multiplicative.toAdd.injective
      simp [cyclicGenerator, toAdd_pow, nsmul_eq_mul]
    change ρ (inr (cyclicGenerator σ.degree)) ^ σ.degree = 1
    rw [← map_pow, ← map_pow, he, map_one, map_one]

variable {T₀ : TorusCoordinates D.base.principalSeriesBorel} {R₀ : RootData T₀}
  {T : TorusCoordinates D.upper.principalSeriesBorel} {R : RootData T}

private local instance cyclicExpansionHaar : D.upper.normalizedHaar.IsHaarMeasure := by
  unfold SimilitudeModel.normalizedHaar
  infer_instance

set_option maxHeartbeats 1000000 in
/-- A cyclic representation contributes either an expansion with the prescribed
spherical value, or zero on the spherical and all jointly regular elementary tests. -/
theorem cyclicExpansion_or_zero
    (hR₀ : D.base.HasMatrixRootData T₀ R₀ (MonoidHom.id D.base.T) none)
    (hR : D.upper.HasMatrixRootData T R (MonoidHom.id D.upper.T) none)
    (hw : ElementaryTraceWeights R) (hs : SphericalWeightSeparation R)
    (hc : D.upper.principalSeriesBorel.SphericalCFunctionStatement R)
    (ht : D.normComparison.TwistedSphericalSeparation R R₀)
    (ρ : Representation ℂ D.UpperCyclicGroup V) (hirr : ρ.IsIrreducible)
    (hρ : IsAdmissible (ρ.comp inl))
    (hA : Representation.IsIrreducible (ρ.comp inl) → ∀ v ∈ fixedVectors (ρ.comp inl) D.upper.K.subgroup,
      ρ (inr (cyclicGenerator D.degree)) v = v)
    {φ : SchwartzBruhat D.upper.G}
    (hφ : φ ∈ Hecke.TestFunction.biInvariant D.upper.K.subgroup D.upper.K.subgroup) :
    let d := twistedDistribution D.upper.normalizedHaar (ρ.comp inl) hρ
      (ρ (inr (cyclicGenerator D.degree)))
    D.normComparison.TwistedExpansion R R₀ (D.upper.sphericalEigenvalue φ) d (d φ) ∨
      (d φ = 0 ∧ ∀ t, IsRegularTorusPoint R t → IsRegularTorusPoint R₀ (D.normComparison.norm t) →
        testValues D.upper.principalSeriesBorel D.action d t = 0) := by
  let : NeZero D.degree := ⟨D.cyclic.pos.ne'⟩
  let : NeZero D.cyclicBorelAction.degree := ⟨D.cyclicBorelAction.degree_pos.ne'⟩
  dsimp only
  by_cases hi : Representation.IsIrreducible (ρ.comp inl)
  · by_cases hv : fixedVectors (ρ.comp inl) D.upper.iwahori = ⊥
    · exact Or.inr ⟨D.upper.sphericalTrace_zero_of_no_iwahori _ hρ _ hv hφ,
        D.twistedTest_zero_of_no_iwahori _ hρ hv (D.cyclicBorelAction.restrictionGenerator ρ) hR hR₀⟩
    exact Or.inl (D.twistedExpansion_of_iwahori hR₀ hR hw hs hc ht _ hρ hi hv
      (D.cyclicBorelAction.restrictionGenerator ρ) (hA hi) hφ)
  have he := cyclicRestrictionVanishing D.upper.G D.degree (cyclicPowerHom D.action D.action_period)
    V ρ hirr hi hρ D.upper.normalizedHaar
  right
  rw [he]
  refine ⟨rfl, fun t _ _ => ?_⟩
  unfold testValues
  split <;> rfl

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
