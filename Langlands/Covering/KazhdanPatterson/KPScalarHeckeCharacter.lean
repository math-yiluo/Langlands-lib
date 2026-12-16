import Langlands.Covering.KazhdanPatterson.KPTraceAutomorphicKernel
import Langlands.Covering.KazhdanPatterson.KPDiscreteCentralCharacter
import Langlands.Covering.KazhdanPatterson.KPTraceCoverData

/-! # The scalar Hecke character of a genuine discrete summand -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity WeilHilbertSymbol
open scoped NNReal

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift

/-- The image in the adelic cover of the corrected scalar power at one
finite place, using the twisted local model. -/
def finiteScalarPower (v : Global.FinitePlace K)
    (a : (HeightOneSpectrum.adicAbv K v).Completionˣ) : C.datum.cocycle.Extension :=
  kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
    (scalarPowerLift (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ) n a)

/-- Restrict the central action along the corrected scalar power homomorphism.
It gives a Hecke character trivial on positive real ideles, with each finite
component acting through the local scalar power lift. -/
theorem exists_scalarHeckeCharacter :
    letI := C.topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {X : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    ∃ χ : HeckeCharacter K, (∀ t : ℝ≥0ˣ, χ.onIdeles (PositiveRealIdeles.full K t) = 1) ∧
      ∀ (v : Global.FinitePlace K) (a : (HeightOneSpectrum.adicAbv K v).Completionˣ) (x : Lp ℂ 2 ν),
        x ∈ X → kpL2RightAction ν hν (C.finiteScalarPower v a) x =
        (χ.finiteComponent v (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom a) : ℂ) • x := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  intro ν hν hfin X hX
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs C.hcoeff C.hTor
  obtain ⟨η⟩ := nonempty_kpDiscreteCentralCharacter hν hσ C.levels C.proj (Nat.succ_ne_zero _)
    (fun a => Subtype.ext a.property) hX
  let L := adelicScalarPowerHom hζ c C.hc C.ρ C.hJ C.s C.hs C.hcoeff
  have hL : Continuous L := continuous_adelicScalarPowerHom hζ c C.hc C.ρ C.hJ C.s C.hs C.hcoeff
    C.levels C.proj
  let ψ : Ideles K →ₜ* ℂˣ := ⟨η.character.comp L, η.continuous.comp hL⟩
  have hp (a : Kˣ) : ψ (Global.diagonalUnits K a) = 1 := η.trivial _
    (adelicScalarPowerHom_principal_mem hζ c C.hc C.ρ C.hJ C.s C.hs C.hcoeff C.rationalLift hσ a)
  let χ := HeckeCharacter.ofIdeleCharacter ψ hp
  refine ⟨χ, fun t => η.trivial _ (adelicScalarPowerHom_positiveReal_mem hζ c C.hc C.ρ C.hJ
    C.s C.hs C.hcoeff C.rationalLift t), ?_⟩
  intro v a x hx
  unfold finiteScalarPower
  rw [← adelicScalarPower_twisted hζ v c C.hc C.ρ C.hJ C.s C.hs C.hcoeff a]
  have h := η.acts (L (kpPlaceIdeleInclusion (.inl v) a)) x hx
  change _ = (ψ (kpPlaceIdeleInclusion (.inl v) a) : ℂ) • x at h
  exact h.trans (congrArg (fun b : Ideles K => (ψ b : ℂ) • x) (kpPlaceIdeleInclusion_inl v a))

end Langlands.KazhdanPatterson.KPTraceCoverData
