import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCartanBases
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallMeasuredNormalization

/-! # Agreement of the root quotients with the measured wall charts -/

noncomputable section
set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.RealReductive MeasureTheory MeasureTheory.Measure Module
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootBases

open Wall ArchimedeanFactors

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q L S : ParabolicPair R} {T : ParabolicPair L.zeroLevi}
  (B : RootBases S) (r : ℝ≥0) (a : WeylLift S P) (b : WeylLift S Q)

private local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩

/-- The quotient volume for a lift with a specified target label. -/
def rootVolume (w : WeylLift P Q) [MeasurableSpace w.domain] : Measure w.domain :=
  (r ^ finrank ℝ w.reverseSpace • (B.inversionBasis b w).addHaar).map w.expDomain

theorem rootVolume_ratio [MeasurableSpace (a.ratio b).domain] :
    B.rootVolume r b (a.ratio b) = B.quotient r a b := rfl

variable {w : WeylLift P Q} (h : Refines Q L T) (h' : Refines P L T.oppositePair)
  (hw : w.rep = 1) [MeasurableSpace T.nilradicalSubgroup] [BorelSpace T.nilradicalSubgroup]
  [MeasurableSpace w.domain] [BorelSpace w.domain]

/-- The volume on the inner nilradical in the common root basis. -/
def wallVolume : Measure T.nilradicalSubgroup :=
  ((r ^ finrank ℝ w.reverseSpace : ℝ≥0) : ℝ≥0∞) • expVolume T (B.wallBasis b h h' hw)

omit [MeasurableSpace w.domain] [BorelSpace w.domain] in
theorem wallVolume_haar (hr : r ≠ 0) : IsHaarMeasure (B.wallVolume r b h h' hw) := by
  have := expVolume_haar T (B.wallBasis b h h' hw)
  exact IsHaarMeasure.smul _ (ENNReal.coe_ne_zero.mpr (pow_ne_zero _ hr)) ENNReal.coe_ne_top

private theorem quotient_of_basis {n : ℕ} (e : Basis (Fin n) ℝ T.nilradical)
    (he : ∀ k, h.inversionBasis h' hw e k ∈ Set.range (B.inversionBasis b w)) :
    h.quotientMeasure h' hw (((r ^ n : ℝ≥0) : ℝ≥0∞) • expVolume T e) = B.rootVolume r b w := by
  have hn : n = finrank ℝ w.reverseSpace := by
    simpa using Fintype.card_congr ((h.inversionBasis h' hw e).indexEquiv (B.inversionBasis b w))
  have hh := addHaar_eq_of_subset (h.inversionBasis h' hw e) (B.inversionBasis b w) he
  rw [h.quotient_expVolume h' hw, ← addHaar_eq_map, hh, hn]
  rfl

theorem wallVolume_forward :
    h.quotientMeasure h' hw (B.wallVolume r b h h' hw) = B.rootVolume r b w := by
  apply B.quotient_of_basis r b h h' hw (B.wallBasis b h h' hw)
  intro k
  rw [B.wallBasis_forward]
  exact Set.mem_range_self k

variable [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]

omit [MeasurableSpace w.domain] [BorelSpace w.domain] in
theorem wallVolume_backward (ha : a.rep = 1) (hb : b.rep = 1) (hc : B.CartanPaired) :
    h.reverseMeasure h' hw (B.wallVolume r b h h' hw) = B.rootVolume r a w.inverseLift := by
  let : MeasurableSpace T.oppositePair.nilradicalSubgroup := borel _
  let : BorelSpace T.oppositePair.nilradicalSubgroup := ⟨rfl⟩
  rw [wallVolume, h.reverse_expVolume h' hw]
  exact B.quotient_of_basis r a h' h.twice (Refines.inverse_rep hw) _
    (B.wallBasis_backward a b h h' hw ha hb hc)

/-- For Cartan-paired bases, the two root volumes are the measures of a
single inner chart and its Cartan image. -/
theorem wallCoordinates (ha : a.rep = 1) (hb : b.rep = 1) (hc : B.CartanPaired)
    {H : P.splitPart} (hT : ∀ X : T.splitPart, (X : 𝔸) ∈ ℝ ∙ (H : 𝔸)) :
    (h.chart h' hw hT).Coordinates (B.wallVolume r b h h' hw)
      (B.rootVolume r b w) (B.rootVolume r a w.inverseLift) := by
  rw [← B.wallVolume_forward r b h h' hw, ← B.wallVolume_backward r a b h h' hw ha hb hc]
  exact h.measuredChart h' hw _ hT

include h h' hw in
omit [MeasurableSpace T.nilradicalSubgroup] [BorelSpace T.nilradicalSubgroup] in
/-- Pass from the unnormalized line tests to inversion at the same root volumes. -/
theorem normalize_of_tests (hr : r ≠ 0) (ha : a.rep = 1) (hb : b.rep = 1) (hc : B.CartanPaired)
    {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup} (hu : σ.IsUnitary)
    (hadm : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    {H : P.splitPart} (hH : H ≠ 0) (hT : ∀ X : T.splitPart, (X : 𝔸) ∈ ℝ ∙ (H : 𝔸))
    {α : Dual ℝ P.splitPart} (hd : P.IsTraceDual α H) (hi : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α)
    {D : WallSpectrum} (tests : HasLineTests w σ (B.rootVolume r b w)
      (B.rootVolume r a w.inverseLift) D H) :
    HasNormalization w σ (B.rootVolume r b w) (B.rootVolume r a w.inverseLift) D H hu := by
  let : MeasurableSpace T.nilradicalSubgroup := borel _
  let : BorelSpace T.nilradicalSubgroup := ⟨rfl⟩
  let ν := B.wallVolume r b h h' hw
  have : IsHaarMeasure ν := B.wallVolume_haar r b h h' hw hr
  have := h.finiteOnCompacts h' hw ν
  have := h.finiteOnCompacts_reverse h' hw ν
  rw [← B.wallVolume_forward r b h h' hw, ← B.wallVolume_backward r a b h h' hw ha hb hc] at tests ⊢
  obtain ⟨A, C, p, ht⟩ := tests
  exact ⟨A, C, ht.normalize (h.measuredChart h' hw ν hT) hw hu hadm (h.measureLaw h' hw ν)
    (h.measureLaw_reverse h' hw ν) hH hd hi⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootBases
