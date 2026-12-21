import Langlands.Endoscopy.EllipticSL2.ProperOrbit

/-! # Convergence of the two regular elliptic orbital integrals -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [NormedField F] {d : F} {z : Torus d} {u : Fˣ}

/-- Conjugation on the left quotient by the centralizer. -/
def quotientOrbit (δ : SL(2, F)) : orbitQuotient δ → SL(2, F) :=
  twistedOrbitFunction (MonoidHom.id _) δ id

@[simp] theorem quotientOrbit_mk (δ x : SL(2, F)) :
    quotientOrbit δ (leftQuotientMap (orbitCentralizer δ) x) = x⁻¹ * δ * x := rfl

theorem quotientOrbit_continuous (δ : SL(2, F)) : Continuous (quotientOrbit δ) := by
  apply (leftQuotient_isOpenQuotientMap (orbitCentralizer δ)).isQuotientMap.continuous_iff.mpr
  change Continuous (fun x : SL(2, F) => x⁻¹ * δ * x)
  fun_prop

variable [ProperSpace F] [Fact (¬ IsSquare d)]

theorem sl2_locallyCompact (F : Type) [NormedField F] [ProperSpace F] :
    LocallyCompactSpace (SL(2, F)) := by
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → F))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

attribute [local instance] sl2_locallyCompact

theorem orbitCentralizer_compact (hz : z.val.val.im ≠ 0) (u : Fˣ) (i : Bool) :
    IsCompact (orbitCentralizer (orbitRep z u i) : Set (SL(2, F))) :=
  (orbitRep_proper hz u i).isCompact_preimage (isCompact_singleton (x := orbitRep z u i))

theorem quotientOrbit_proper (hz : z.val.val.im ≠ 0) (u : Fˣ) (i : Bool) :
    IsProperMap (quotientOrbit (orbitRep z u i)) := by
  let δ := orbitRep z u i
  have hp := leftQuotient_isOpenQuotientMap (orbitCentralizer δ)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨quotientOrbit_continuous _, ?_⟩
  intro C hC
  rw [← Set.image_preimage_eq (quotientOrbit δ ⁻¹' C) hp.surjective]
  exact ((orbitRep_proper hz u i).isCompact_preimage hC).image hp.continuous

attribute [local instance high] orbitMeasurable
attribute [local instance] orbitBorel

theorem pairIntegrable_of_compactSupport (hz : z.val.val.im ≠ 0) (ν : OrbitMeasures z u)
    (hν : ∀ i, IsFiniteMeasureOnCompacts (ν i)) {f : SL(2, F) → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) : PairIntegrable ν f := by
  intro i
  have := hν i
  have := leftQuotient_t2Space _ (orbitCentralizer_compact hz u i).isClosed
  have := leftQuotient_locallyCompactSpace (orbitCentralizer (orbitRep z u i))
  have he : twistedOrbitFunction (MonoidHom.id _) (orbitRep z u i) f =
      f ∘ quotientOrbit (orbitRep z u i) := by
    funext q
    induction q using Quotient.inductionOn with | _ x => rfl
  rw [he]
  apply (hf.comp (quotientOrbit_continuous _)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro ((quotientOrbit_proper hz u i).isCompact_preimage hc)
  intro q hq
  exact notMem_tsupport_iff_eventuallyEq.mp hq |>.eq_of_nhds

theorem CompatibleOrbits.pairIntegrable [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))]
    [MeasurableSpace (Torus d)] {μ : Measure (SL(2, F))} {dt : Measure (Torus d)}
    {ν : OrbitMeasures z u} (h : CompatibleOrbits μ dt ν) (hz : z.val.val.im ≠ 0)
    {f : SL(2, F) → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) : PairIntegrable ν f := by
  refine pairIntegrable_of_compactSupport hz ν (fun i => ?_) hf hc
  obtain ⟨_, _, _, _, _, hcompat⟩ := h.2 i
  exact hcompat.regular.toIsFiniteMeasureOnCompacts

end Langlands.Endoscopy.EllipticSL2
