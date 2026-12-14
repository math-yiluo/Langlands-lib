import Langlands.Shimura.Unitary.HarrisClozelSplitMatrixMatching
import Langlands.Shimura.Unitary.HarrisClozelTraceChart
import Langlands.Shimura.Unitary.AuxiliarySplitPlace
import Langlands.Automorphic.CuspidalSpectralPresentation
import Langlands.Automorphic.PadicLocalCategory

/-! # Auxiliary split places with regular tests for a cuspidal presentation -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.Automorphic.Unramified.WeakInduction
open scoped Classical TensorProduct NumberField

namespace Langlands.Shimura.HarrisClozel
open FiniteUnitary KottwitzUnramified
open scoped PlaceFactor

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  [CompactSpace (AdeleQuotient F)]
  {S : CuspidalOperatorRealization F r} (P : CuspidalSpectralPresentation.{0, 0} S)

/-- A good rational place with a split real-subfield component, away from
all exceptional places of the given spectral presentation above that prime. -/
structure AuxiliaryRegularPlace where
  q : Global.FinitePlace ℚ
  good : IsDivisionGoodPlace D q
  v : FinitePlacesAbove E q
  split : IsSplitPlace E F v.1
  outside : ∀ w : FinitePlacesAbove F q, w.1 ∉ P.exceptional

/-- The auxiliary place may avoid any finite set of rational primes. -/
theorem exists_auxiliaryRegularPlace [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
    (s : Finset (Global.FinitePlace ℚ)) :
    ∃ a : AuxiliaryRegularPlace D P, a.q ∉ s := by
  let _ : Algebra ℚ (Adeles E) := ((algebraMap E (Adeles E)).comp (algebraMap ℚ E)).toAlgebra
  let bad := eventually_cofinite.mp (eventually_isDivisionGoodPlace D)
  let t := s ∪ bad.toFinset ∪ P.exceptional.image (fun w => w.under (𝓞 ℚ))
  let u := t.biUnion fun q => (Finset.univ : Finset (FinitePlacesAbove E q)).image Subtype.val
  obtain ⟨v, hv, hs⟩ := splitPlaceOutside (K := F) u
  let q := v.under (𝓞 ℚ)
  let i : FinitePlacesAbove E q := ⟨v, liesOver_under v⟩
  have hn : q ∉ t := fun h => hv (Finset.mem_biUnion.mpr
    ⟨q, h, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
  simp only [t, Finset.mem_union, not_or] at hn
  have hg : IsDivisionGoodPlace D q := by
    by_contra hb
    exact hn.1.2 (bad.mem_toFinset.mpr hb)
  refine ⟨⟨q, hg, i, hs, ?_⟩, hn.1.1⟩
  intro w hw
  exact hn.2 (Finset.mem_image.mpr ⟨w.1, hw, finitePlacesAbove_under q w⟩)

variable {D P} (a : AuxiliaryRegularPlace D P)

/-- The integral chart of the good rational place supplies matrix coordinates
at either CM place over the chosen split component. -/
def AuxiliaryRegularPlace.chart (w : FinitePlacesAbove F a.v.1) :
    FiniteCompletion F w.1 ⊗[F] A ≃ₐ[FiniteCompletion F w.1]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F w.1) :=
  (divisionGoodChart D a.good).charts (finitePlacesAboveTower a.q ⟨a.v, w⟩)

attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup

omit [IsScalarTower E F A] in
/-- Nonvanishing tests for the actual embedded representation at either CM place. -/
theorem AuxiliaryRegularPlace.nonempty_tests (w : FinitePlacesAbove F a.v.1)
    (hi : (P.localComponent w.1).IsIrreducible) (ha : (P.localComponent w.1).IsAdmissible) :
    Nonempty (SplitMatrixTests (CompletionPadic.padicField w.1) (P.localComponent w.1).representation
      ((P.localComponent w.1).isAdmissible_canonical_iff.mpr ha)) := by
  have hn : w.1 ∉ P.exceptional := a.outside (finitePlacesAboveTower a.q ⟨a.v, w⟩)
  exact splitMatrixTests_nonempty _ _ _ hi (P.hasSpectrum w.1 hn).1

end Langlands.Shimura.HarrisClozel
