import Langlands.BaseChange.TwistedCharacter.CyclicSliceAmbientTest
import Langlands.BaseChange.TwistedCharacter.TwistedSliceNeighborhood
import Langlands.BaseChange.TwistedCharacter.TwistedSliceOrbitalTransfer
import Langlands.BaseChange.FiniteAlgebraAnalyticNorm

/-! # Orbital descent near a semisimple cyclic norm -/

noncomputable section

namespace Langlands.BaseChange

open Function MeasureTheory MeasureTheory.Measure QuotientIntegration Set
  HarmonicAnalysis UnitConjugation TraceFormula _root_.Topology

private theorem quotientOrbitProperty_of_eq {G : Type*} [Group G]
    {H J : Subgroup G} (h : H = J) (a : LeftQuotient H → ℂ) (b : LeftQuotient J → ℂ)
    (hab : ∀ g, a (leftQuotientMap H g) = b (leftQuotientMap J g))
    (P : (K : Subgroup G) → (LeftQuotient K → ℂ) → Prop) (ha : P H a) : P J b := by
  subst J
  have he : a = b := by
    funext q
    exact Quotient.inductionOn q hab
  simpa only [he] using ha

/-- Right translation of the normalized component preserves twisted stabilizers. -/
theorem twistedCentralizer_twistedAdjoint_mul {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (σ : E ≃ₐ[F] E) (δ z : GeneralLinear n E) :
    twistedCentralizer (Units.map (twistedAdjointAlgEquiv σ δ).toMonoidHom) z =
      twistedCentralizer (entrywiseAut σ n) (z * δ) := by
  ext x
  change twistedConj (Units.map (twistedAdjointAlgEquiv σ δ).toMonoidHom) x z = z ↔
    twistedConj (entrywiseAut σ n) x (z * δ) = z * δ
  rw [← twistedConj_twistedAdjoint_mul, mul_left_inj]

/-- Agreement of an ambient orbit function with a fixed-algebra orbital integral
for compatible measures having the same stabilizer pushforward. -/
def SliceOrbitalComparison {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    (j : Aˣ →* G) (μG : Measure G) (μA : Measure Aˣ) (y : A) (b : SchwartzBruhat A)
    (H : Subgroup G) (a : LeftQuotient H → ℂ) : Prop :=
  let T := conjugationCentralizer y
  ∀ [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
    [MeasurableSpace T] [BorelSpace T] [MeasurableMul T]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant] [μH.Regular]
    (μT : Measure T) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (νG : Measure (LeftQuotient H)) (νS : Measure (LeftQuotient T)),
    IsCompatible H μG μH νG → IsCompatible T μA μT νS →
    μH.map Subtype.val = μT.map (fun t : T => j t.val) →
    (∀ c : SchwartzBruhat A, Integrable (orbitalIntegrand y c) νS) →
    Integrable a νG ∧ (∫ q, a q ∂νG) = ∫ q, orbitalIntegrand y b q ∂νS

section Descent

variable {K E : Type*} [NontriviallyNormedField K] [ProperSpace K] [CharZero K]
  [SecondCountableTopology K] [TotallyDisconnectedSpace K] [Field E] [Algebra K E]
  [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [IsModuleTopology K E]
  {n l : ℕ} {σ : E ≃ₐ[K] E}

local notation "G" => GeneralLinear n E
local notation "M" => Matrix (Fin n) (Fin n) E
local notation "α[" d "]" => twistedAdjointAlgEquiv σ d
local notation "S[" d "]" => adjointFixedAlgebra (twistedAdjointAlgEquiv σ d)

set_option maxHeartbeats 600000 in
/-- One descended test on the fixed algebra recovers all ambient orbital integrals
in a fixed-algebra slice whose norm parameter lies near the base parameter. -/
theorem exists_cyclicSliceOrbitalDescent (hσ : IsCyclicAlgebra σ l) (δ : G)
    (hδ : Module.End.IsSemisimple (α[δ]).toLinearMap)
    [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
    [MeasurableSpace (S[δ])ˣ] [BorelSpace (S[δ])ˣ]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsInvInvariant]
    (μS : Measure (S[δ])ˣ) [μS.IsHaarMeasure] (f : SchwartzBruhat G) :
    letI : IsTopologicalRing (S[δ]) := inferInstanceAs (IsTopologicalRing (S[δ]).toSubring)
    ∃ (V : Set (S[δ])), IsOpen V ∧ 0 ∈ V ∧ (∀ y ∈ V, IsUnit (1 + y)) ∧
      ∃ (W : Set (Fin n → K)), IsClopen W ∧ normCoefficients hσ δ ∈ W ∧
      ∃ b : SchwartzBruhat (S[δ]),
        ∀ (u : (S[δ])ˣ), u.val - 1 ∈ V →
          let j := Units.map (S[δ]).val.toMonoidHom
          let d := j u * δ
          normCoefficients hσ d ∈ W →
          SliceOrbitalComparison j μG μS (u.val - 1) b
            (twistedCentralizer (entrywiseAut σ n) d)
            (twistedOrbitFunction (entrywiseAut σ n) d f) := by
  dsimp only
  let : Module.Finite K E := hσ.1
  let : IsModuleTopology K M := inferInstanceAs (IsModuleTopology K (Fin n → Fin n → E))
  let : NormedRing M := finiteAlgebraNormedRing K M
  let : NormedAlgebra K M := finiteAlgebraNormedAlgebra K M
  let : CompleteSpace M := FiniteDimensional.complete K M
  let : CompleteSpace (S[δ]) := FiniteDimensional.complete K (S[δ])
  let : LocallyCompactSpace M := LocallyCompactSpace.of_finiteDimensional_of_complete K M
  let : LocallyCompactSpace (S[δ]) := LocallyCompactSpace.of_finiteDimensional_of_complete K (S[δ])
  let e := (Module.finBasis K M).equivFun.toContinuousLinearEquiv.toHomeomorph
  let : SecondCountableTopology M := e.secondCountableTopology
  let : TotallyDisconnectedSpace M := e.symm.totallyDisconnectedSpace
  let : LocallyCompactSpace G := Units.isOpenEmbedding_val.locallyCompactSpace
  let : LocallyCompactSpace (S[δ])ˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  let : SecondCountableTopology G := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  let : SecondCountableTopology (S[δ])ˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  let : TotallyDisconnectedSpace G :=
    Units.isOpenEmbedding_val.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let α := α[δ]
  obtain ⟨V, hOpen, hZero, hV, hInv, hTransport⟩ := exists_twistedSliceNeighborhood α hδ
  let : LocallyCompactSpace V := hOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let Ω := range (twistedSliceConjugation α hV)
  have hΩ : IsOpen Ω := (isOpenMap_twistedSliceConjugation α hV hOpen).isOpen_range
  have hss := cyclicNorm_isSemisimple_of_twistedAdjoint hσ.pow_eq_one δ hδ
  obtain ⟨W, hW, hδW, g, hg⟩ :=
    exists_cyclicSliceTestRestriction hσ δ hss Ω hΩ (one_mem_twistedSliceSaturation α hV hZero)
      (twistedSliceSaturation_twistedInvariant α hV) f
  obtain ⟨b, hb⟩ := exists_twistedSliceOrbitalTransfer α hV hOpen hInv hTransport μG μS g
  refine ⟨V, hOpen, hZero, fun y hy => (hV hy).1, W, hW, hδW, b, ?_⟩
  intro u hu hd
  let y : V := ⟨u.val - 1, hu⟩
  let z := twistedSlicePoint α hV y
  have hz : z = Units.map (S[δ]).val.toMonoidHom u := by
    apply Units.ext
    rw [show z = twistedSlicePoint α hV y from rfl, twistedSlicePoint, twistedSliceConjugation,
      adjointConjugationOnUnits_val,
      adjointConjugationMap]
    simp [y]
  have hy : cyclicNormSliceParameter hσ δ z ∈ W := by
    rw [cyclicNormSliceParameter, hz]
    exact hd
  let d := z * δ
  let a := g ∘ twistedSliceOrbitMap α hV y
  let θ := Units.map α.toMonoidHom
  let P := SliceOrbitalComparison (Units.map (S[δ]).val.toMonoidHom) μG μS y.val b
  have hComparison : P (twistedCentralizer θ z) a := by
    intro _ _ _ _ _ _ _ _ _ _ μH _ _ _ μT _ _ νG νS hνG hνS hMeasure hConv
    exact hb y μH μT νG νS hνG hνS hMeasure hConv
  have hag (x : G) :
      a (leftQuotientMap (twistedCentralizer θ z) x) =
        twistedOrbitFunction (entrywiseAut σ n) d f
          (leftQuotientMap (twistedCentralizer (entrywiseAut σ n) d) x) := by
    rw [show a (leftQuotientMap (twistedCentralizer θ z) x) =
        g (twistedSliceToSaturation α hV (x⁻¹, y)) from rfl,
      ← SchwartzBruhat.extendZero_apply_subtype hΩ g]
    change SchwartzBruhat.extendZero hΩ g (twistedSliceConjugation α hV (x⁻¹, y)) =
      f (twistedConj (entrywiseAut σ n) x (z * δ))
    rw [twistedSliceConjugation_inv]
    exact hg x z hy
  have hactual : P (twistedCentralizer (entrywiseAut σ n) d)
      (twistedOrbitFunction (entrywiseAut σ n) d f) :=
    quotientOrbitProperty_of_eq (twistedCentralizer_twistedAdjoint_mul σ δ z)
      a (twistedOrbitFunction (entrywiseAut σ n) d f) hag P hComparison
  change P (twistedCentralizer (entrywiseAut σ n) (Units.map (S[δ]).val.toMonoidHom u * δ))
    (twistedOrbitFunction (entrywiseAut σ n) (Units.map (S[δ]).val.toMonoidHom u * δ) f)
  rw [← hz]
  exact hactual

end Descent

end Langlands.BaseChange
