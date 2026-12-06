import Langlands.BaseChange.TwistedCharacter.CyclicNormAdjointSemisimple
import Langlands.BaseChange.TwistedCharacter.CyclicSliceOrbitalDescent

/-! # Orbital descent under semisimplicity of a matrix norm -/

noncomputable section

namespace Langlands.BaseChange

open JacquetLanglands MeasureTheory QuotientIntegration Set HarmonicAnalysis TraceFormula
open SigmaLiftCharacterIdentity (coefficients)

section Cyclic

variable {K E : Type*} [NontriviallyNormedField K] [ProperSpace K] [CharZero K]
  [SecondCountableTopology K] [TotallyDisconnectedSpace K] [Field E] [Algebra K E]
  [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [IsModuleTopology K E]
  {n l : ℕ} {σ : E ≃ₐ[K] E}

local notation "S[" d "]" => adjointFixedAlgebra (twistedAdjointAlgEquiv σ d)

/-- One fixed-algebra test gives the orbital comparison on an open slice over a
clopen window of norm coefficients. -/
def HasCyclicSliceOrbitalDescent (hσ : IsCyclicAlgebra σ l) (δ : GeneralLinear n E)
    [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
    [MeasurableSpace (S[δ])ˣ] [BorelSpace (S[δ])ˣ]
    (μG : Measure (GeneralLinear n E)) (μS : Measure (S[δ])ˣ)
    (f : SchwartzBruhat (GeneralLinear n E)) : Prop :=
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
            (twistedOrbitFunction (entrywiseAut σ n) d f)

/-- A semisimple cyclic norm suffices for orbital descent on the twisted slice. -/
theorem exists_cyclicSliceOrbitalDescent_of_cyclicNorm (hσ : IsCyclicAlgebra σ l)
    (δ : GeneralLinear n E) (hN : HasSemisimpleCyclicNorm σ l δ)
    [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
    [MeasurableSpace (S[δ])ˣ] [BorelSpace (S[δ])ˣ]
    (μG : Measure (GeneralLinear n E)) [μG.IsHaarMeasure] [μG.IsInvInvariant]
    (μS : Measure (S[δ])ˣ) [μS.IsHaarMeasure] (f : SchwartzBruhat (GeneralLinear n E)) :
    HasCyclicSliceOrbitalDescent hσ δ μG μS f :=
  exists_cyclicSliceOrbitalDescent hσ δ (isSemisimple_twistedAdjoint_of_cyclicNorm hσ δ hN)
    μG μS f

end Cyclic

private theorem cyclicNorm_one_self {K : Type*} [Field K] {n : ℕ} (x : GeneralLinear n K) :
    cyclicNorm (1 : K ≃ₐ[K] K) 1 x = x := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, cyclicNorm_succ, cyclicNorm_zero, pow_zero,
    entrywiseAut_one_apply, one_mul]

private theorem normCoefficients_one_self {K : Type*} [Field K] {n : ℕ} (x : GeneralLinear n K) :
    normCoefficients (isCyclicAlgebra_one (F := K)) x = coefficients x := by
  apply normCoefficients_eq_of_associated
  have hb : baseChange K K n x = x := by
    ext i j
    rfl
  exact ⟨1, by simp only [cyclicNorm_one_self, inv_one, one_mul, mul_one, hb]⟩

section Ordinary

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K] [CharZero K]
  [SecondCountableTopology K] [TotallyDisconnectedSpace K] {n : ℕ}

local notation "G" => GeneralLinear n K
local notation "S[" x "]" => adjointFixedAlgebra (twistedAdjointAlgEquiv (1 : K ≃ₐ[K] K) x)

/-- Ordinary orbital descent at a semisimple matrix on a clopen characteristic-coefficient
window, with an additive descended test on the matrix centralizer algebra. -/
theorem exists_ordinarySliceOrbitalDescent (x : G) (hx : Module.End.IsSemisimple x.val.toLin')
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (S[x])ˣ] [BorelSpace (S[x])ˣ]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsInvInvariant]
    (μS : Measure (S[x])ˣ) [μS.IsHaarMeasure] (f : SchwartzBruhat G) :
    letI : IsTopologicalRing (S[x]) := inferInstanceAs (IsTopologicalRing (S[x]).toSubring)
    ∃ (V : Set (S[x])), IsOpen V ∧ 0 ∈ V ∧ (∀ y ∈ V, IsUnit (1 + y)) ∧
      ∃ (W : Set (Fin n → K)), IsClopen W ∧ coefficients x ∈ W ∧
      ∃ b : SchwartzBruhat (S[x]),
        ∀ (u : (S[x])ˣ), u.val - 1 ∈ V →
          let j := Units.map (S[x]).val.toMonoidHom
          let d := j u * x
          coefficients d ∈ W →
          SliceOrbitalComparison j μG μS (u.val - 1) b
            (twistedCentralizer (MonoidHom.id G) d)
            (twistedOrbitFunction (MonoidHom.id G) d f) := by
  let : IsTopologicalRing (S[x]) := inferInstanceAs (IsTopologicalRing (S[x]).toSubring)
  have hθ : entrywiseAut (1 : K ≃ₐ[K] K) n = MulEquiv.refl G :=
    MulEquiv.ext entrywiseAut_one_apply
  have hN : HasSemisimpleCyclicNorm (1 : K ≃ₐ[K] K) 1 x := by
    unfold HasSemisimpleCyclicNorm
    rwa [cyclicNorm_one_self]
  have h := exists_cyclicSliceOrbitalDescent_of_cyclicNorm isCyclicAlgebra_one x hN μG μS f
  unfold HasCyclicSliceOrbitalDescent at h
  obtain ⟨V, hV, hV0, hVu, W, hW, hWx, b, hb⟩ := h
  refine ⟨V, hV, hV0, hVu, W, hW, by simpa only [normCoefficients_one_self] using hWx, b, ?_⟩
  intro u hu
  dsimp only
  intro hd
  let j := Units.map (S[x]).val.toMonoidHom
  let d := j u * x
  change SliceOrbitalComparison j μG μS (u.val - 1) b
    (twistedCentralizer (MulEquiv.refl G) d) (twistedOrbitFunction (MulEquiv.refl G) d f)
  rw [← hθ]
  exact hb u hu (by simpa only [normCoefficients_one_self] using hd)

end Ordinary

end Langlands.BaseChange
