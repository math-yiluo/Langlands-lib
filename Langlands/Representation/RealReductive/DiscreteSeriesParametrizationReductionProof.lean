import Langlands.Representation.RealReductive.CompactCentreDiscreteSeriesEquivalence
import Langlands.Representation.RealReductive.CompactCentreDiscreteSeriesInfinitesimalCharacter
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationReductionStatement
import Langlands.Representation.RealReductive.DiscreteSeriesSliceReductionProof

/-! # Reduction of discrete series parametrization to the semisimple case -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open private parametrizationOnSlice from
  Langlands.Representation.RealReductive.DiscreteSeriesParametrizationStatement

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The compact central product transfers the semisimple parametrization to the
connected norm-one group. -/
theorem discreteSeriesParametrizationReduction :
    DiscreteSeriesParametrizationReductionStatement.{u, v, w} R := by
  intro hProduct hExp hExpD hSemi hR hconn
  let S := R.zeroReductive hR
  let : ConnectedSpace R.zeroGroup := hconn
  change ∀ [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup],
    parametrizationOnSlice.{u, v, w} S
  intro _ _ μ hμ 𝔱 h𝔱
  let : μ.IsHaarMeasure := hμ
  have hInner := R.zeroReductive_isInnerType hR
  have htop : S.zeroGroup = ⊤ := zeroReductive_zeroGroup_eq_top_of_split R hR
  have hZ := S.center_le_compactCartanSubgroup 𝔱
  obtain ⟨P, hP⟩ := hProduct hR hconn (S.isCompact_center_of_le_compactCartan h𝔱 hZ)
  obtain ⟨C⟩ := hP 𝔱 h𝔱
  let : MeasurableSpace P.derivedGroup.zeroGroup := borel _
  let : BorelSpace P.derivedGroup.zeroGroup := ⟨rfl⟩
  let : MeasurableSpace (centreIdentityComponent R.zeroGroup) := borel _
  let : BorelSpace (centreIdentityComponent R.zeroGroup) := ⟨rfl⟩
  obtain ⟨m, τ, hm, hτ, hprob, hpush⟩ := P.haar_product μ hμ
  let : m.IsHaarMeasure := hm
  let : τ.IsHaarMeasure := hτ
  let : IsProbabilityMeasure τ := hprob
  have hSD := hSemi P.derivedGroup
  refine ⟨?_, ?_, ?_, ?_, hZ, ?_⟩
  · intro π hirr hπ
    obtain ⟨lam, hlam⟩ := C.discreteSeries_exhaustion h𝔱 (hExpD P.derivedGroup) hSD
      hpush π hirr hπ
    exact ⟨lam, ⟨hlam.2.1, hlam.2.2.1⟩, hlam⟩
  · rintro lam ⟨hHC, hReg⟩
    exact C.discreteSeries_realization h𝔱 (hExpD P.derivedGroup) hSD hpush lam hHC hReg
  · intro lam lam' π π' hπ hπ'
    exact C.discreteSeries_equivalence hInner (hExp hR) h𝔱 hSD hpush hπ hπ'
  · intro lam π hπ
    obtain ⟨ξ, hξcont, hξ, hact⟩ := discreteSeriesParameterCentreAction S htop hInner
      (hExp hR) hZ hπ
    obtain ⟨χ, hHC, hχ, hscalar⟩ := C.discreteSeries_infinitesimalCharacter hSD hpush
      hZ hπ hξcont hξ (fun z x => hact ⟨z, centreIdentityComponent_le_center z.property⟩ x)
    exact ⟨_, _, χ, hHC, hχ, hscalar⟩
  · intro lam π hπ
    exact discreteSeriesParameterCentreAction S htop hInner (hExp hR) hZ hπ

end Langlands.RealReductive
