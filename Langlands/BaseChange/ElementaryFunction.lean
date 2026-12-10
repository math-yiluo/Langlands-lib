import Langlands.Representation.Hecke.TestFunction
import Langlands.Shimura.Levels
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Elementary functions from compact conjugation saturations -/

noncomputable section

namespace Langlands.BaseChange

open HarmonicAnalysis MeasureTheory Shimura

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The saturation of `(K ∩ M) t` by twisted conjugation under `K`.
The ordinary support uses the identity automorphism. -/
def elementarySupport (K : CompactOpenLevel G) (M : Subgroup G) (t : G) (σ : MulAut G) :
    Set G :=
  {x | ∃ k ∈ K.subgroup, ∃ m ∈ K.subgroup ⊓ M, x = k⁻¹ * m * t * σ k}

section Topological

variable [IsTopologicalGroup G] [T2Space G]
  (K : CompactOpenLevel G) (M : Subgroup G) (t : G) (σ : MulAut G)

omit [T2Space G] in
/-- The support is compact as the image of the level and its Levi intersection. -/
theorem isCompact_elementarySupport (hM : IsClosed (M : Set G)) (hσ : Continuous σ) :
    IsCompact (elementarySupport K M t σ) := by
  have h := (K.isCompact.prod (K.isCompact.inter_right hM)).image
    (f := fun p : G × G => p.1⁻¹ * p.2 * t * σ p.1) (by fun_prop)
  convert h using 1
  ext x
  constructor
  · rintro ⟨k, hk, m, hm, rfl⟩
    exact ⟨(k, m), ⟨hk, hm⟩, rfl⟩
  · rintro ⟨⟨k, m⟩, ⟨hk, hm⟩, rfl⟩
    exact ⟨k, hk, m, hm, rfl⟩

variable [MeasurableSpace G]

/-- Labesse's characteristic function on the generator component, divided by
`μ(K)`. The argument of the function is the group coordinate of that component. -/
def elementaryTest (μ : Measure G) (hM : IsClosed (M : Set G)) (hσ : Continuous σ)
    (hopen : IsOpen (elementarySupport K M t σ)) : SchwartzBruhat G :=
  ((μ (K.subgroup : Set G)).toReal : ℂ)⁻¹ •
    Hecke.TestFunction.characteristic ⟨(isCompact_elementarySupport K M t σ hM hσ).isClosed, hopen⟩
      (isCompact_elementarySupport K M t σ hM hσ)

@[simp] theorem elementaryTest_apply (μ : Measure G) (hM : IsClosed (M : Set G))
    (hσ : Continuous σ) (hopen : IsOpen (elementarySupport K M t σ)) (x : G) :
    elementaryTest K M t σ μ hM hσ hopen x =
      ((μ (K.subgroup : Set G)).toReal : ℂ)⁻¹ *
        (elementarySupport K M t σ).indicator (fun _ => (1 : ℂ)) x := rfl

end Topological

end Langlands.BaseChange
