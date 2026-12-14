import Langlands.BaseChange.Unitary.SimilitudeSpectrumSpan
import Langlands.BaseChange.TwistedCharacter.Devissage
import Langlands.Representation.Unitary.AdmissibleSemisimplicityProof

/-! # Local spectra from finitely generated unitarizable representations -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
set_option genSizeOf false
set_option maxRecDepth 3000

namespace Langlands.BaseChange.Unitary

open HarmonicAnalysis MeasureTheory Module

section Local

variable {G : Type} [Group G] [TopologicalSpace G] (θ : G ≃* G)

/-- A finitely generated admissible unitarizable representation with a twisted
endomorphism. The endomorphism can incorporate the action of an outside test. -/
structure UnitaryTraceModel where
  π : Rep.{0} ℂ G
  admissible : IsAdmissible π.ρ
  unitary : IsUnitarizable π.ρ
  finite : Module.Finite (MonoidAlgebra ℂ G) π.ρ.asModule
  operator : π.ρ.IntertwiningMap (π.ρ.comp θ.toMonoidHom)

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] {θ}

/-- The trace of the integrated local action composed with the chosen operator. -/
def UnitaryTraceModel.distribution (B : UnitaryTraceModel θ) : Distribution G :=
  twistedDistribution μ B.π.ρ B.admissible B.operator.toLinearMap

/-- It suffices to include the twisted characters of irreducibles. -/
theorem UnitaryTraceModel.distribution_mem (B : UnitaryTraceModel θ)
    (L : Submodule ℂ (Distribution G))
    (hL : ∀ (ρ : Rep.{0} ℂ G) (ha : IsAdmissible ρ.ρ), ρ.ρ.IsIrreducible →
      ∀ A : ρ.ρ.Equiv (ρ.ρ.comp θ.toMonoidHom), twistedDistribution μ ρ.ρ ha A.toLinearMap ∈ L) :
    B.distribution μ ∈ L := by
  have hcofinal (U : OpenSubgroup G) :
      ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ K ≤ U := by
    obtain ⟨K, hKU, hK, _⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ U
    exact ⟨K, hK, hKU⟩
  let : IsSemisimpleModule (MonoidAlgebra ℂ G) B.π.ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule B.π.ρ).mp
      (admissibleUnitarySemisimplicity G hcofinal _ B.π.ρ B.admissible B.unitary)
  let := B.finite
  let D := SmoothRep.of B.π.ρ B.admissible.1
  let : IsSemisimpleModule (MonoidAlgebra ℂ G) D.representation.asModule :=
    inferInstanceAs (IsSemisimpleModule (MonoidAlgebra ℂ G) B.π.ρ.asModule)
  let : IsNoetherian (MonoidAlgebra ℂ G) D.representation.asModule :=
    inferInstanceAs (IsNoetherian (MonoidAlgebra ℂ G) B.π.ρ.asModule)
  exact twistedDistribution_mem_of_semisimple μ θ L D B.admissible B.operator
    fun W ha hi _ A => hL (Rep.of W.representation) ha hi A

end Local

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

/-- An untwisted model gives an ordinary character combination. -/
theorem unitaryTrace_mem_ordinarySpan (B : UnitaryTraceModel (MulEquiv.refl E.base.G)) :
    B.distribution E.base.normalizedHaar ∈ similitudeOrdinarySpan E := by
  apply B.distribution_mem E.base.normalizedHaar
  intro ρ ha hi A
  obtain ⟨c, hc, _⟩ := admissibleSchur_scalarEndomorphism ρ.ρ ha hi A.toIntertwiningMap
  have he : A.toLinearMap = c • (1 : Module.End ℂ ρ.V) :=
    congrArg (fun T : ρ.ρ.IntertwiningMap ρ.ρ => T.toLinearMap) hc
  rw [he, twistedDistribution_smul, twistedDistribution_one]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨ρ, ha, hi⟩, rfl⟩)

/-- A twisted upper model gives a combination of normalized cyclic characters. -/
theorem unitaryTrace_mem_cyclicSpan (B : UnitaryTraceModel E.action) :
    B.distribution E.upper.normalizedHaar ∈ similitudeCyclicSpan E := by
  apply B.distribution_mem E.upper.normalizedHaar
  intro ρ ha hi A
  obtain ⟨t, z, _, he⟩ := exists_similitudeCyclicTerm E ρ.ρ ha hi A
  rw [he]
  exact Submodule.smul_mem _ z (Submodule.subset_span ⟨t, rfl⟩)

end Langlands.BaseChange.Unitary
