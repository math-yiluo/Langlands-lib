import Langlands.BaseChange.Unitary.PrincipalSeriesTraceInterpolation
import Langlands.BaseChange.Unitary.PrincipalSeriesSphericalTraceProof
import Langlands.BaseChange.Unitary.SimilitudePrincipalSeriesSatakeProof
import Langlands.BaseChange.Unitary.SimilitudeTwistedSeparationAssembly

/-! # The prescribed spherical values for a Satake norm pair -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries MeasureTheory HarmonicAnalysis

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)
  {U : Type*} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ C.G U)

/-- The eigenvalue function on torus characters attached to a spherical test. -/
noncomputable def sphericalEigenvalue (f : SchwartzBruhat C.G) :
    (C.principalSeriesBorel.borel.M →* ℂˣ) → ℂ := fun χ => C.satakeTransform f χ

private local instance satakeExpansionHaar : C.normalizedHaar.IsHaarMeasure := by
  unfold normalizedHaar
  infer_instance

theorem hasSphericalValue_of_satake (h2 : IsUnit (2 : S)) (hρ : IsAdmissible ρ)
    (A : Module.End ℂ U) (hA : ∀ v ∈ fixedVectors ρ C.K.subgroup, A v = v)
    {f : SchwartzBruhat C.G} (hf : f ∈ Hecke.TestFunction.biInvariant C.K.subgroup C.K.subgroup)
    (a : (C.principalSeriesBorel.borel.M →* ℂˣ) → ℂ)
    (ha : ∀ χ : C.principalSeriesBorel.UnramifiedCharacter,
      C.satakeTransform f χ.toMonoidHom = a χ.toMonoidHom) :
    C.principalSeriesBorel.HasSphericalValue ρ a (twistedDistribution C.normalizedHaar ρ hρ A f) := by
  intro χ i hi
  refine C.principalSeriesBorel.sphericalTrace (C.principalSeriesBorel_isIwasawa h2).exists_mul_mem
    C.normalizedHaar U ρ hρ A hA χ i hi f (a χ.toMonoidHom) hf ?_
  rw [← ha χ]
  exact C.principalSeriesSatake h2 χ f hf

/-- In the absence of Iwahori invariants the integrated spherical operator vanishes. -/
theorem sphericalTrace_zero_of_no_iwahori (hρ : IsAdmissible ρ)
    (A : Module.End ℂ U) (hv : fixedVectors ρ C.iwahori = ⊥)
    {f : SchwartzBruhat C.G} (hf : f ∈ Hecke.TestFunction.biInvariant C.K.subgroup C.K.subgroup) :
    twistedDistribution C.normalizedHaar ρ hρ A f = 0 := by
  rw [twistedDistribution_apply]
  rw [← map_zero (FiniteRankEnd.trace (V := U))]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have h := Hecke.integratedAction_mem_fixedVectors C.normalizedHaar ρ hρ.1 hf (A v)
  have he : Hecke.integratedAction C.normalizedHaar ρ hρ.1 f (A v) ∈ fixedVectors ρ C.iwahori :=
    fun k => h ⟨k.val, C.iwahori_le_K k.property⟩
  rw [hv] at he
  exact he

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)
  {T₀ : TorusCoordinates D.base.principalSeriesBorel} {R₀ : RootData T₀}
  {T : TorusCoordinates D.upper.principalSeriesBorel} {R : RootData T}

set_option maxHeartbeats 600000 in
/-- The base trace of a norm pair is extracted by the upper Satake eigenvalue. -/
theorem ordinaryExpansion_of_iwahori
    (hR₀ : D.base.HasMatrixRootData T₀ R₀ (MonoidHom.id D.base.T) none)
    (hR : D.upper.HasMatrixRootData T R (MonoidHom.id D.upper.T) none)
    (hw : ElementaryTraceWeights R₀) (hs : SphericalWeightSeparation R₀)
    (hc : D.base.principalSeriesBorel.SphericalCFunctionStatement R₀)
    {U : Type*} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ D.base.G U)
    (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) (hv : fixedVectors ρ D.base.iwahori ≠ ⊥)
    {f : SchwartzBruhat D.base.G} {φ : SchwartzBruhat D.upper.G} (hf : IsNormPair D f φ) :
    D.normComparison.OrdinaryExpansion R₀ (D.upper.sphericalEigenvalue φ)
      (Character.distribution D.base.normalizedHaar ρ hρ)
      (Character.distribution D.base.normalizedHaar ρ hρ f) := by
  have h2 := (two_ne_zero (α := F)).isUnit
  refine (D.compatibleChambers hR₀ hR).ordinaryExpansion hw hs
    (fun a b => Subtype.ext (D.base.torus_commute a b).eq) hρ
    (D.base.exists_principalSeriesModel_of_iwahori ρ hρ hirr hv)
    (D.base.hasAntidominantModel_of_spherical ρ h2 hR₀ hw hc hρ hirr) ?_
  rw [← twistedDistribution_one]
  refine D.base.hasSphericalValue_of_satake ρ h2 hρ 1 (fun _ _ => rfl) hf.1 _ ?_
  intro χ
  exact hf.2.2 ⟨χ.toMonoidHom, fun _ ht => χ.trivial_on_level ht⟩

set_option maxHeartbeats 900000 in
/-- The upper trace is extracted by the same Satake eigenvalue. -/
theorem twistedExpansion_of_iwahori
    (hR₀ : D.base.HasMatrixRootData T₀ R₀ (MonoidHom.id D.base.T) none)
    (hR : D.upper.HasMatrixRootData T R (MonoidHom.id D.upper.T) none)
    (hw : ElementaryTraceWeights R) (hs : SphericalWeightSeparation R)
    (hc : D.upper.principalSeriesBorel.SphericalCFunctionStatement R)
    (ht : D.normComparison.TwistedSphericalSeparation R R₀)
    {U : Type*} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ D.upper.G U)
    (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) (hv : fixedVectors ρ D.upper.iwahori ≠ ⊥)
    (A : D.cyclicBorelAction.Generator ρ)
    (hA : ∀ v ∈ fixedVectors ρ D.upper.K.subgroup, A.op v = v)
    {φ : SchwartzBruhat D.upper.G}
    (hφ : φ ∈ Hecke.TestFunction.biInvariant D.upper.K.subgroup D.upper.K.subgroup) :
    D.normComparison.TwistedExpansion R R₀ (D.upper.sphericalEigenvalue φ)
      (twistedDistribution D.upper.normalizedHaar ρ hρ A.op.toLinearMap)
      (twistedDistribution D.upper.normalizedHaar ρ hρ A.op.toLinearMap φ) := by
  have h2 : IsUnit (2 : D.extension.L) := by
    have h := (two_ne_zero (α := F)).isUnit.map (algebraMap F D.extension.L)
    rwa [map_ofNat] at h
  have hz := D.upper.hasSphericalValue_of_satake ρ h2 hρ A.op.toLinearMap hA hφ
    (D.upper.sphericalEigenvalue φ) (fun _ => rfl)
  have hd := D.compatibleChambers hR₀ hR
  by_cases h : Nontrivial (fixedVectors ρ D.upper.K.subgroup)
  · have : Finite D.base.principalSeriesBorel.W := Finite.of_injective _
      (D.base.principalSeriesMatrixModel (two_ne_zero (α := F)).isUnit).weylPerm_injective
    obtain ⟨η, V, hη, hm⟩ := D.upper.hasAntidominantModel_of_spherical ρ h2 hR hw hc hρ hirr h
    obtain ⟨χ, hχ, -, hi⟩ := D.hasPullbackEmbedding hR₀ hR hs D.continuous_action
      (A.transport hm.2.2.some) hm.1 ⟨η, hη, hm.2.1⟩
    exact hd.twistedExpansion_spherical hs ht (fun x y => Subtype.ext (D.upper.torus_commute x y).eq)
      (fun w => ⟨_, D.upper.classOf_weylRepresentative h2 w⟩) A hρ hirr hA h hχ
      (V := V) ⟨hm.1, hi, hm.2.2⟩ hz
  obtain ⟨η, V, hm⟩ := D.upper.exists_principalSeriesModel_of_iwahori ρ hρ hirr hv
  refine hd.twistedExpansion_nonspherical hs hw
    (fun a ha b hb => (D.upper.torus_commute ⟨a, ha⟩ ⟨b, hb⟩).eq)
    D.continuous_action ?_ (D.elementaryTraceDensity_mul_halfModulus_norm R₀ hR₀) ?_ A hρ h hm hz
  · cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ r => exact D.exists_twistedElementaryTraceLevel hR hR₀
  intro ψ x hx
  obtain ⟨χ, r, hr⟩ := D.exists_pullback_of_stable T₀ ψ x hx
  exact ⟨χ, r.classOf, by rw [hr]; rfl⟩

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
