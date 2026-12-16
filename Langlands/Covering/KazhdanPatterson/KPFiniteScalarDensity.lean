import Langlands.Covering.KazhdanPatterson.KPTraceSingularPower
import Langlands.Covering.KazhdanPatterson.KPGeometricDensity
import Langlands.BaseChange.TwistedCharacter.EmbeddedTestPushforward
import Langlands.HarmonicAnalysis.Distribution.Convolution
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalDensityProof
import Langlands.BaseChange.RegularSemisimpleOrbit
import Langlands.TraceFormula.PiOrbitalProductFormula

/-! # Determination of scalar values by regular orbital integrals -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000
namespace Langlands.KazhdanPatterson
open BaseChange JacquetLanglands QuotientIntegration TraceFormula _root_.MeasureTheory
open HarmonicAnalysis UnitConjugation GeneralLinear
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ}
local notation "G" => GeneralLinear r F
local notation "M" => Matrix (Fin r) (Fin r) F

/-- The test on the full matrix algebra obtained by extending the group test by zero. -/
def kpMatrixExtension (f : SchwartzBruhat G) : SchwartzBruhat M := by
  have := LocalFieldTopology.t2Space F
  exact openEmbeddingTestExtension (isOpenEmbedding_generalLinearVal F F r) f

theorem kpMatrixExtension_val (f : SchwartzBruhat G) (x : G) :
    kpMatrixExtension f x.val = f x := by
  have := LocalFieldTopology.t2Space F
  exact openEmbeddingTestExtension_apply (isOpenEmbedding_generalLinearVal F F r) f x

private theorem orbitalZero_out {x : G} {f : G → ℂ} (h : kpTraceOrbitalZero x f)
    (H : Subgroup G) (he : H = glCentralizer x)
    [m : MeasurableSpace (LeftQuotient H)] [b : BorelSpace (LeftQuotient H)]
    (ν : Measure (LeftQuotient H)) (hr : ν.Regular)
    (hi : ∀ g, MeasurePreserving (rightTranslate H g) ν ν) :
    (∫ q, f ((Quotient.out q)⁻¹ * x * Quotient.out q) ∂ν) = 0 := by
  subst H
  have hm : m = borel _ := b.measurable_eq
  subst m
  refine Eq.trans ?_ (h ν hr hi)
  apply integral_congr_ae
  filter_upwards with q
  have heq := twistedOrbitFunction_mk (MonoidHom.id G) x f (Quotient.out q)
  rw [Quotient.out_eq] at heq
  exact heq.symm

private theorem extension_nonunit (f : SchwartzBruhat G) (x : M) (hx : ¬ IsUnit x)
    (u : G) : kpMatrixExtension f ((u⁻¹).val * x * u.val) = 0 := by
  have := LocalFieldTopology.t2Space F
  apply openEmbeddingTestExtension_apply_of_not_mem (isOpenEmbedding_generalLinearVal F F r) f
  rintro ⟨g,hg⟩
  apply hx
  refine ⟨u * g * u⁻¹, ?_⟩
  change g.val = _ at hg
  rw [Units.val_mul, Units.val_mul, hg, ← mul_assoc, ← mul_assoc, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, mul_one]

theorem kpMatrixExtension_regularVanishing [MeasurableSpace G] [BorelSpace G]
    (f : SchwartzBruhat G) (hf : ∀ x : G, IsRegularSemisimple x → kpTraceOrbitalZero x f) :
    RegularOrbitalVanishing F M (kpMatrixExtension f) := by
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  intro X hX m b μ _ η _ _ ν hν hc
  rw [orbitalDistribution_apply]
  by_cases hu : IsUnit X
  · obtain ⟨x,rfl⟩ := hu
    have he : conjugationCentralizer x.val = glCentralizer x := by
      ext u
      rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff,
        mem_conjugationCentralizer_iff]
      exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩
    refine Eq.trans ?_ (orbitalZero_out (hf x (kpCharpoly_separable_of_mem_regularSet hX))
      _ he ν hν.regular hν.right_invariant)
    apply integral_congr_ae
    filter_upwards with q
    have H := orbitalIntegrand_mk x.val (kpMatrixExtension f) (Quotient.out q)
    rw [Quotient.out_eq] at H
    exact H.trans (kpMatrixExtension_val f ((Quotient.out q)⁻¹ * x * Quotient.out q))
  · have hz : orbitalIntegrand X (kpMatrixExtension f) = 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | h u => exact extension_nonunit f X hu u
    simp [hz]

theorem kpScalar_zero_of_orbitalZero [CharZero F] (f : SchwartzBruhat G)
    (hf : ∀ x : G, IsRegularSemisimple x → kpTraceOrbitalZero x f) (a : Fˣ) :
    f (scalar a) = 0 := by
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  have : IsModuleTopology F M := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  let T := Distribution.dirac (scalar a : G).val
  have ht : IsConjugationInvariant T := by
    apply (isConjugationInvariant_iff _).mpr
    intro u g
    change g (conjugationHomeomorph u (scalar a : G).val) = g (scalar a).val
    rw [conjugationHomeomorph_apply]
    apply congrArg g
    change (u * scalar a * u⁻¹).val = _
    rw [← Matrix.GeneralLinearGroup.scalar_commute, mul_assoc, mul_inv_cancel, mul_one]
  rw [← kpMatrixExtension_val]
  exact lieAlgebraRegularOrbitalDensity F M (kpMatrixExtension f)
    (kpMatrixExtension_regularVanishing f hf) T ht

/-- Agreement on every regular orbit determines the scalar values. -/
theorem kpScalar_eq_of_orbitalEq [CharZero F] (f g : SchwartzBruhat G)
    (h : ∀ x : G, IsRegularSemisimple x → ∀ ν : Measure (LeftQuotient (glCentralizer x)),
      ν.Regular → (∀ u, MeasurePreserving (rightTranslate _ u) ν ν) →
        orbitalIntegral x ν f = orbitalIntegral x ν g) (a : Fˣ) :
    f (scalar a) = g (scalar a) := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_sigmaCompactSpace F r
  apply sub_eq_zero.mp
  apply kpScalar_zero_of_orbitalZero (f - g) _ a
  intro x hx ν hr hi
  have hc (φ : SchwartzBruhat G) : Integrable (twistedOrbitFunction (MonoidHom.id G) x φ) ν := by
    have hφ : Continuous (twistedOrbitFunction (MonoidHom.id G) x φ) := by
      rw [regularSemisimpleOrbitFunction_eq_comp x hx]
      exact φ.continuous.comp (continuous_subtype_val.comp (regularSemisimpleOrbitHomeomorph x hx).continuous)
    exact hφ.integrable_of_hasCompactSupport (hasCompactSupport_regularSemisimpleOrbitFunction x hx
      φ.hasCompactSupport)
  change orbitalIntegralLinear x ν hc (f - g) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (h x hx ν hr hi)

end Langlands.KazhdanPatterson
