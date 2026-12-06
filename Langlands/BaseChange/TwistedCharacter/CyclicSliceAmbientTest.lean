import Langlands.BaseChange.TwistedCharacter.SemisimpleNormFiber
import Langlands.BaseChange.TwistedCharacter.TwistedSlicePrincipalAveraging
import Langlands.HarmonicAnalysis.Distribution.FiberwiseTestRestriction
import Langlands.Representation.Hecke.TestFunction

noncomputable section

namespace Langlands.BaseChange

open Set TraceFormula HarmonicAnalysis

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n l : ℕ}

local notation "G" => GeneralLinear n E

theorem unitsMap_twistedAdjointAlgEquiv (σ : E ≃ₐ[F] E) (δ x : G) :
    Units.map (twistedAdjointAlgEquiv σ δ).toMonoidHom x = δ * entrywiseAut σ n x * δ⁻¹ :=
  Units.ext rfl

/-- Right translation by the base point takes conjugation in normalized coordinates
to twisted conjugation in the original group. -/
theorem twistedConj_twistedAdjoint_mul (σ : E ≃ₐ[F] E) (δ x z : G) :
    twistedConj (Units.map (twistedAdjointAlgEquiv σ δ).toMonoidHom) x z * δ =
      twistedConj (entrywiseAut σ n) x (z * δ) := by
  rw [twistedConj, unitsMap_twistedAdjointAlgEquiv]
  simp [twistedConj, mul_assoc]

/-- The parameter of a normalized slice point is the norm parameter after right
translation by the base point. -/
def cyclicNormSliceParameter {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ l) (δ : G)
    (z : G) : Fin n → F :=
  normCoefficients hσ (z * δ)

theorem cyclicNormSliceParameter_twistedConj {σ : E ≃ₐ[F] E}
    (hσ : IsCyclicAlgebra σ l) (δ x z : G) :
    cyclicNormSliceParameter hσ δ
        (twistedConj (Units.map (twistedAdjointAlgEquiv σ δ).toMonoidHom) x z) =
      cyclicNormSliceParameter hσ δ z := by
  simp only [cyclicNormSliceParameter, twistedConj_twistedAdjoint_mul, normCoefficients_twistedConj]

section Cutoff

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K] [CharZero K]
  [TotallyDisconnectedSpace K] [Algebra K E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
  [IsModuleTopology K E] {σ : E ≃ₐ[K] E}

/-- On an open invariant neighborhood of the translated identity, a single test
agrees with the ambient test along every orbit whose norm parameter is nearby. -/
theorem exists_cyclicSliceTestRestriction (hσ : IsCyclicAlgebra σ l) (δ : G)
    (hδ : Module.End.IsSemisimple (cyclicNorm σ l δ).val.toLin')
    (U : Set G) (hU : IsOpen U) (hOne : 1 ∈ U)
    (hinv : ∀ x z : G, z ∈ U →
      twistedConj (Units.map (twistedAdjointAlgEquiv σ δ).toMonoidHom) x z ∈ U)
    (f : SchwartzBruhat G) :
    ∃ W : Set (Fin n → K), IsClopen W ∧ normCoefficients hσ δ ∈ W ∧
      ∃ g : SchwartzBruhat U,
        ∀ x z : G, cyclicNormSliceParameter hσ δ z ∈ W →
          SchwartzBruhat.extendZero hU g
              (twistedConj (Units.map (twistedAdjointAlgEquiv σ δ).toMonoidHom) x z) =
            f (twistedConj (entrywiseAut σ n) x (z * δ)) := by
  let t : G ≃ₜ G := Homeomorph.mulRight δ
  let f₀ := Hecke.TestFunction.pullback t f
  have hopen : IsOpen (t '' U) := t.isOpenMap _ hU
  have hδU : δ ∈ t '' U := ⟨1, hOne, one_mul δ⟩
  have hstable (x d : G) (hd : d ∈ t '' U) :
      twistedConj (entrywiseAut σ n) x d ∈ t '' U := by
    obtain ⟨z, hz, rfl⟩ := hd
    exact ⟨_, hinv x z hz, twistedConj_twistedAdjoint_mul σ δ x z⟩
  have hfiber := normCoefficients_fiber_subset_of_open_twistedInvariant hσ hδ hopen hδU hstable
  have hcenter : normCoefficients hσ δ ∈
      SchwartzBruhat.testRestrictionDomain (cyclicNormSliceParameter hσ δ) U f₀ := by
    rintro ⟨z, ⟨_, hz⟩, hparam⟩
    exact hz (t.injective.mem_set_image.mp (hfiber hparam))
  have hp : Continuous (cyclicNormSliceParameter hσ δ) :=
    (continuous_normCoefficients hσ).comp t.continuous
  obtain ⟨W, hW, hδW, g, hg⟩ :=
    SchwartzBruhat.exists_testRestrictionNear hp hU f₀ hcenter
  refine ⟨W, hW, hδW, g, fun x z hz => ?_⟩
  rw [← twistedConj_twistedAdjoint_mul]
  exact hg _ ((cyclicNormSliceParameter_twistedConj hσ δ x z).symm ▸ hz)

end Cutoff

section Saturation

variable {K R : Type*} [NontriviallyNormedField K] [ProperSpace K]
  [NormedRing R] [NormedAlgebra K R] [FiniteDimensional K R]
  (α : R ≃ₐ[K] R)

theorem twistedSliceSaturation_twistedInvariant
    {V : Set (adjointFixedAlgebra α)} (hV : V ⊆ adjointConjugationDomain α)
    (x z : Rˣ) (hz : z ∈ range (twistedSliceConjugation α hV)) :
    twistedConj (Units.map α.toMonoidHom) x z ∈
      range (twistedSliceConjugation α hV) := by
  obtain ⟨⟨g, y⟩, rfl⟩ := hz
  refine ⟨(x⁻¹ * g, y), ?_⟩
  rw [twistedSliceConjugation_mul]
  simp [adjointComponentHomeomorph, twistedConj, map_inv]

theorem one_mem_twistedSliceSaturation
    {V : Set (adjointFixedAlgebra α)} (hV : V ⊆ adjointConjugationDomain α) (hZero : 0 ∈ V) :
    (1 : Rˣ) ∈ range (twistedSliceConjugation α hV) := by
  refine ⟨(1, ⟨0, hZero⟩), Units.ext ?_⟩
  rw [twistedSliceConjugation, adjointConjugationOnUnits_val, adjointConjugationMap]
  simp

end Saturation

end Langlands.BaseChange
