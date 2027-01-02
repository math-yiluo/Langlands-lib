import Langlands.Stabilization.Local.WeightedPadic.OrbitHeightSupport
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceComponentVanishingProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceProperOrbitSymmetryProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierCharacterSymmetryProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.LaurentExponent

/-! # Unramified twists and support of one character integral -/
noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F}
open HarishChandraSchwartz HarishChandraSchwartz.RationalSemistandard
open HarishChandraSchwartz.RationalSourceFourierData
attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

namespace OrbitHeight

variable (s : RationalSourceFourierData.{0,0} X.G)
  (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar)

open Plancherel RationalSemistandard.FourierInversion GlobalSynthesis
open Aubert.General
attribute [local instance] rationalInducedNonarchimedean

/-- Synthesis of the Fourier section at a single index, without the external weight. -/
private def synthesis : s.SchwartzSpace →ₗ[ℂ] rationalPoints X.G → ℂ :=
  (componentPacket s.reductive s.centerInclusion s.splitComponent s.quotientHaar s.compactData
    s.comparison.presentation s.finiteIndex s.packets t).comp
    (((LinearMap.proj t).comp s.fourierFamily).codRestrict _ (fun h =>
      WavePacketPairing.fourierFamily_mem_componentSpace_of_compact_eq s.reductive
        s.centerInclusion s.splitComponent s.quotientHaar s.compactData s.compact_isCompact
        s.iwasawa s.embedding s.maximal s.generic s.squareIntegrableWeight s.normalization
        s.tempered s.embedding_closed s.special t (s.compactData_compact t.1) h))

private theorem synthesis_apply (h : s.SchwartzSpace) (y : rationalPoints X.G) :
    synthesis (X := X) s t h y =
    (letI := sourceAmbientHaar_isMulRightInvariant s.reductive s.compact_isCompact
     characterOrbitIntegral s.reductive s.maximal s.generic s.compact_isCompact s.iwasawa
       s.embedding s.squareIntegrableWeight s.centerInclusion s.splitComponent s.quotientHaar
       s.compactData s.tempered s.comparison s.finiteIndex s.packets t
       (OrbitSelection.choose _ _ _ t) h y) := by
  let := sourceAmbientHaar_isMulRightInvariant s.reductive s.compact_isCompact
  exact componentPacket_eq_characterOrbitIntegral s.reductive s.maximal s.generic s.compact_isCompact
    s.iwasawa s.embedding s.squareIntegrableWeight s.centerInclusion s.splitComponent s.quotientHaar
    s.compactData s.normalization s.tempered s.comparison s.finiteIndex s.packets t
    (OrbitSelection.choose _ _ _ t) h
    (WavePacketPairing.fourierFamily_mem_componentSpace_of_compact_eq s.reductive
      s.centerInclusion s.splitComponent s.quotientHaar s.compactData s.compact_isCompact
      s.iwasawa s.embedding s.maximal s.generic s.squareIntegrableWeight s.normalization
      s.tempered s.embedding_closed s.special t (s.compactData_compact t.1) h) y

private theorem synthesis_twist (χ : rationalUnitaryUnramifiedCharacters X.G)
    (h : s.SchwartzSpace) (y : rationalPoints X.G) :
    synthesis (X := X) s t (rationalSchwartzUnitaryTwist s.reductive s.compact_isCompact
      s.iwasawa s.embedding χ h) y = (χ.val y : ℂ) * synthesis (X := X) s t h y := by
  let := sourceAmbientHaar_isMulRightInvariant s.reductive s.compact_isCompact
  let dg := RationalDynamicSource.ambientHaar s.compact s.compact_isCompact
  have : dg.IsInvInvariant :=
    HarishChandraSchwartz.isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant dg
  let sel := OrbitSelection.choose s.centerInclusion s.splitComponent s.quotientHaar t
  let e := twistPointEquiv s.centerInclusion s.splitComponent s.quotientHaar χ t.1 t.2
  let dm := componentOrbitMeasure s.centerInclusion s.splitComponent s.quotientHaar s.finiteIndex t
  have hm : MeasurePreserving e dm dm :=
    measurePreserving_orbitHomeomorph s.centerInclusion s.splitComponent s.quotientHaar s.finiteIndex
      t.1 t.2 t.2 (twistClass s.centerInclusion s.splitComponent s.quotientHaar χ t.1)
      (MulEquiv.refl _) continuous_id continuous_id
      (twistClass_smul s.centerInclusion s.splitComponent s.quotientHaar χ t.1)
      (twistClass_mem_orbit s.centerInclusion s.splitComponent s.quotientHaar χ t.1 t.2)
      (map_mul_unitaryCharacterHaar s.centerInclusion s.splitComponent s.finiteIndex t.1)
  let H := rationalSchwartzUnitaryTwist s.reductive s.compact_isCompact s.iwasawa s.embedding χ h
  let J := characterIntegrand s.reductive s.maximal s.generic s.compact_isCompact s.iwasawa
    s.embedding s.squareIntegrableWeight s.centerInclusion s.splitComponent s.quotientHaar
    s.compactData s.tempered s.comparison s.packets t sel
  rw [synthesis_apply, synthesis_apply]
  change (∫ a, J H y a ∂dm) = (χ.val y : ℂ) * (∫ a, J h y a ∂dm)
  rw [← hm.integral_comp e.measurableEmbedding (J H y), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  -- The selected representative at the translated point may differ from the twisted one.
  let A := sel.val a
  let B := twistRepresentative s.centerInclusion s.splitComponent s.quotientHaar χ t.1 t.2 A
  have hpoint : componentOrbitPoint s.centerInclusion s.splitComponent s.quotientHaar t
      (sel.val (e a)) = componentOrbitPoint s.centerInclusion s.splitComponent s.quotientHaar t B := by
    rw [sel.property]
    exact (congrArg e (sel.property a)).symm.trans
      (twistPointEquiv_componentOrbitPoint s.centerInclusion s.splitComponent s.quotientHaar χ
        t.1 t.2 A)
  have hind := formalDegreeCharacter_eq_of_point_eq s.reductive s.maximal s.generic
    s.compact_isCompact s.iwasawa s.embedding s.squareIntegrableWeight s.centerInclusion
    s.splitComponent s.quotientHaar s.compactData s.normalization s.tempered t _ _ hpoint H y
  have hd := componentDensity_twistPointEquiv s.centerInclusion s.splitComponent s.quotientHaar
    s.reductive s.comparison.presentation s.packets χ t.1 t.2 a
  have hdeg := componentFormalDegree_twistRepresentative s.centerInclusion s.splitComponent
    s.quotientHaar s.compactData χ t.1 t.2 A
  have ht := semistandardInducedCharacterTwist s.reductive s.maximal s.generic s.compact_isCompact
    s.iwasawa s.embedding s.centerInclusion s.splitComponent s.quotientHaar s.compactData
    s.squareIntegrableWeight s.tempered χ t.1 A.val B.val
    (unitaryOrbitRepresentative_isDiscreteSeries (chosenLeviModel t.1).normCharacters
      (orbitRepresentative (chosenLeviModel t.1) (s.centerInclusion t.1) (s.splitComponent t.1)
        (s.quotientHaar t.1) t.2) _ _ _ (orbitRepresentative_isSquareIntegrable
          (chosenLeviModel t.1) (s.centerInclusion t.1) (s.splitComponent t.1)
          (s.quotientHaar t.1) t.2) A)
    (unitaryOrbitRepresentative_isDiscreteSeries (chosenLeviModel t.1).normCharacters
      (orbitRepresentative (chosenLeviModel t.1) (s.centerInclusion t.1) (s.splitComponent t.1)
        (s.quotientHaar t.1) t.2) _ _ _ (orbitRepresentative_isSquareIntegrable
          (chosenLeviModel t.1) (s.centerInclusion t.1) (s.splitComponent t.1)
          (s.quotientHaar t.1) t.2) B)
    ⟨Representation.Equiv.refl _⟩ h y
  dsimp only [J, characterIntegrand]
  erw [hind, hd]
  unfold formalDegreeCharacter
  erw [← hdeg, ← ht]
  ac_rfl

private theorem separates (a b : rationalDiscreteValuationImage X.G) (h : a ≠ b) :
    ∃ χ : rationalUnitaryImageCharacters X.G, (χ a : ℂ) ≠ (χ b : ℂ) := by
  by_contra! he
  obtain ⟨g, rfl⟩ := rationalValuationImageProjection_surjective X.G a
  obtain ⟨x, rfl⟩ := rationalValuationImageProjection_surjective X.G b
  apply h
  have hc : rationalValuationCoordinates X.G X.D.reductive g =
      rationalValuationCoordinates X.G X.D.reductive x := by
    apply torusCharacter_injective
    funext z
    let χ := (rationalCanonicalUnitaryUnramifiedCharacterCoordinates X.G X.D.reductive).symm z
    rw [← rationalUnitaryUnramifiedCharacter_apply, ← rationalUnitaryUnramifiedCharacter_apply]
    obtain ⟨ψ, hψ⟩ := (rationalCanonicalUnitaryImageUnramifiedContinuousEquiv X.G).surjective χ
    change (χ.val g : ℂ) = (χ.val x : ℂ)
    rw [← hψ]
    exact he ψ
  exact congrArg Additive.toMul ((rationalValuationLatticeEquiv X.G X.D.reductive).injective hc)

private theorem vanish (y : rationalPoints X.G) (E : Finset (rationalDiscreteValuationImage X.G))
    (hy : rationalValuationImageProjection X.G y ∉ E) (h : s.SchwartzSpace)
    (hs : ∀ x, h x ≠ 0 → rationalValuationImageProjection X.G x ∈ E) :
    synthesis (X := X) s t h y = 0 := by
  let p := rationalValuationImageProjection X.G
  induction E using Finset.induction_on generalizing h with
  | empty =>
    have hh : h = 0 := Space.ext fun x => by
      by_contra hx
      exact Finset.notMem_empty _ (hs x hx)
    rw [hh, map_zero, Pi.zero_apply]
  | @insert a E _ ih =>
    rw [Finset.mem_insert, not_or] at hy
    obtain ⟨hne, hy'⟩ := hy
    obtain ⟨ψ, hψ⟩ := separates (X := X) _ _ hne
    let χ := rationalCanonicalUnitaryImageUnramifiedContinuousEquiv X.G ψ
    let H := rationalSchwartzUnitaryTwist s.reductive s.compact_isCompact s.iwasawa s.embedding χ h
    -- Remove the fibre over a while multiplying the output at y by a nonzero scalar.
    have hm : ∀ x, (H - (ψ a : ℂ) • h) x ≠ 0 → p x ∈ E := by
      intro x hx
      change H x - (ψ a : ℂ) * h x ≠ 0 at hx
      have hH : H x = h x * (ψ (p x) : ℂ) := rationalSchwartzUnitaryTwist_apply _ _ _ _ _ _ _
      rw [hH] at hx
      have h0 : h x ≠ 0 := fun h0 => hx (by simp [h0])
      rcases Finset.mem_insert.mp (hs x h0) with he | he
      · change p x = a at he
        exact (hx (by rw [he, mul_comm, sub_self])).elim
      · exact he
    have hz := ih hy' _ hm
    rw [map_sub, Pi.sub_apply, map_smul, Pi.smul_apply, smul_eq_mul] at hz
    dsimp only [H] at hz
    rw [synthesis_twist, ← sub_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hψ)

private theorem finite_image (h : SchwartzBruhat (rationalPoints X.G)) :
    (rationalValuationImageProjection X.G '' Function.support h).Finite :=
  (h.hasCompactSupport.isCompact.image
    (continuous_rationalValuationImageProjection X.G)).finite_of_discrete.subset
      (Set.image_mono (subset_tsupport _))

private theorem support (h : SchwartzBruhat (rationalPoints X.G)) (y : rationalPoints X.G)
    (hy : orbitCharacter X s t h y ≠ 0) :
    ∃ x, h x ≠ 0 ∧ rationalValuationImageProjection X.G x = rationalValuationImageProjection X.G y := by
  by_contra he
  apply hy
  let H := rationalSchwartzOfTestFunction s.compact.isOpen s.compact_isCompact s.iwasawa s.embedding h
  have hv := vanish (X := X) s t y (finite_image (X := X) h).toFinset
    (fun hmem => he ((finite_image (X := X) h).mem_toFinset.mp hmem)) H
    (fun x hx => (finite_image (X := X) h).mem_toFinset.mpr ⟨x, hx, rfl⟩)
  rw [synthesis_apply] at hv
  exact hv

end OrbitHeight

/-- An ordinary orbit preserves valuation support. The two test supports alone
bound the possible displacements in the twisted pairing. -/
theorem orbitHeightSupport : OrbitHeightSupport := by
  intro F _ _ _ _ X
  refine ⟨fun s t => OrbitHeight.support (X := X) s t, ?_⟩
  intro h f
  let p := Plancherel.rationalValuationImageProjection X.G
  let E := (OrbitHeight.finite_image (X := X) h).toFinset
  let D := (OrbitHeight.finite_image (X := X) f).toFinset
  refine ⟨(E ×ˢ D).image (fun z => z.1 * z.2⁻¹), ?_⟩
  intro s t g hg
  refine (integral_congr_ae (g := fun _ => (0 : ℂ))
    (Filter.Eventually.of_forall ?_)).trans (integral_zero _ _)
  intro y
  by_cases hf : f y = 0
  · simp [hf]
  by_cases hc : orbitCharacter X s t h ((rationalTwist X.α).conj g y) = 0
  · simp [hc]
  obtain ⟨x, hx, he⟩ := OrbitHeight.support (X := X) s t h _ hc
  exfalso
  apply hg
  refine Finset.mem_image.mpr ⟨(p x, p y), Finset.mem_product.mpr
    ⟨(OrbitHeight.finite_image (X := X) h).mem_toFinset.mpr ⟨x, hx, rfl⟩,
     (OrbitHeight.finite_image (X := X) f).mem_toFinset.mpr ⟨y, hf, rfl⟩⟩, ?_⟩
  change p x = p (g⁻¹ * y * rationalPoints.mapEquiv X.α g) at he
  change p x * (p y)⁻¹ = p (g⁻¹ * rationalPoints.mapEquiv X.α g)
  rw [he, map_mul, map_mul, map_mul, mul_right_comm (p g⁻¹ * p y), mul_assoc (p g⁻¹) (p y),
    mul_inv_cancel, mul_one]

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
