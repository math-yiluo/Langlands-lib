import Langlands.Endoscopy.Real.LocalFormProduct
import Langlands.Endoscopy.WhittakerTwist
import Langlands.Endoscopy.RankOneTwist
import Langlands.BaseChange.TwistedCharacter.LinearIndependence
import Langlands.Group.GL.LocalFieldTopology

/-! # Normalized finite unit tests for the two sides of a twisted character comparison -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real

open MeasureTheory HarmonicAnalysis Hecke BaseChange

universe u v w i

/-- The compact open indicator divided by its Haar mass. -/
def finiteUnit {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) : SchwartzBruhat G :=
  HeckeAlgebra.toTestFunction μ (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK 1)

/-- The normalized twist acts as the identity on a fixed line detected by the functional. -/
def WhittakerUnitTraceStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (θ : G ≃* G),
    (∀ k ∈ K, θ.symm k ∈ K) →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ G V) (hπ : IsAdmissible π)
      {U : Subgroup G} {ψ : U →* ℂˣ} {Ω : Whittaker.functionals U ψ π}
      (T : WhittakerTwist θ π Ω),
      Module.finrank ℂ (fixedVectors π K.toSubgroup) = 1 →
      (∃ v ∈ fixedVectors π K.toSubgroup, Ω.val v ≠ 0) →
      twistedDistribution μ π hπ T.op.toLinearMap (finiteUnit μ K hK) = 1

/-- The ordinary sum on a stable factor with one spherical member of multiplicity one. -/
def PacketUnitTraceStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    {I : Type i} [Fintype I] {V : I → Type v} [∀ j, AddCommGroup (V j)]
    [∀ j, Module ℂ (V j)] (π : ∀ j, Representation ℂ G (V j))
    (hπ : ∀ j, IsAdmissible (π j)) (j₀ : I),
    Module.finrank ℂ (fixedVectors (π j₀) K.toSubgroup) = 1 →
    (∀ j, j ≠ j₀ → fixedVectors (π j) K.toSubgroup = ⊥) →
    (∑ j, Character.distribution μ (π j) (hπ j) (finiteUnit μ K hK)) = 1

/-- The two unit evaluations use independent local hypotheses. -/
def FiniteSphericalTraceStatement : Prop :=
  WhittakerUnitTraceStatement.{u,v} ∧ PacketUnitTraceStatement.{u,v,i}

section TorusPair

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- Matched units for `GL₂(E)` and the two norm-one tori. The characters
are trivial on the entire compact torus in this spherical example. -/
example (H : WhittakerUnitTraceStatement.{u,v})
    {F : Type w} [Field F] {E : Type u} [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [CharZero E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (_hne : σ ≠ 1)
    [MeasurableSpace (GeneralLinear 2 E)] [BorelSpace (GeneralLinear 2 E)]
    (μ : Measure (GeneralLinear 2 E)) [μ.IsHaarMeasure]
    (K : OpenSubgroup (GeneralLinear 2 E)) (hK : IsCompact (K : Set (GeneralLinear 2 E)))
    (hθ : ∀ k ∈ K, (glTwist σ 2 hσ).symm k ∈ K)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear 2 E) V) (hπ : IsAdmissible π)
    {U : Subgroup (GeneralLinear 2 E)} {ψ : U →* ℂˣ} {Ω : Whittaker.functionals U ψ π}
    (T : WhittakerTwist (glTwist σ 2 hσ) π Ω)
    (hdim : Module.finrank ℂ (fixedVectors π K.toSubgroup) = 1)
    (hΩ : ∃ v ∈ fixedVectors π K.toSubgroup, Ω.val v ≠ 0)
    [MeasurableSpace (rankOneNorm σ).ker]
    (ν : Measure (rankOneNorm σ).ker) [IsProbabilityMeasure ν]
    (χ₁ χ₂ : (rankOneNorm σ).ker →* ℂˣ)
    (h₁ : ∀ x, χ₁ x = 1) (h₂ : ∀ x, χ₂ x = 1)
    (P : LocalFormPair.{i}) (e : P.Test)
    (ht : P.twisted e = twistedDistribution μ π hπ T.op.toLinearMap (finiteUnit μ K hK))
    (hs : P.stable e =
      (∫ x, (χ₁ x : ℂ) ∂ν) * (∫ x, (χ₂ x : ℂ) ∂ν)) :
    P.twisted e = 1 ∧ P.stable e = 1 := by
  refine ⟨ht.trans (H μ K hK (glTwist σ 2 hσ) hθ π hπ T hdim hΩ), ?_⟩
  rw [hs]
  simp [h₁, h₂]

end TorusPair

end Langlands.Endoscopy.Real
