import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegralUnit
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEpsilonReturn

/-! # The product of pinned wall integrals from a single scalar comparison -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive MeasureTheory Set Langlands.Analysis.Meromorphic
open scoped NNReal Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open WeylLift WeylLift.CompactLabel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {a : WeylLift S P} {b : WeylLift P Q} {w : WeylLift S Q}

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _

namespace RootSpectrum

variable (D : RootSpectrum S) (q : Module.Dual ℝ S.splitPart → ℂˣ)
  (i j k : CompactLabel S)

/-- The unit from the pinned normalization, with a constant factor per direction. -/
def pinnedUnit (t : i.pair.ComplexDual) : ℂˣ :=
  ∏ α ∈ (labeling S).crossings i j, q α * (D.blocks α).shiftedUnit (t (D.axisAt i α))

theorem coe_pinnedUnit (t : i.pair.ComplexDual) :
    (D.pinnedUnit q i j t : ℂ) = D.correction q i j t := by
  simp only [pinnedUnit, correction, Units.coe_prod, Units.val_mul,
    ArchimedeanFactors.WallSpectrum.coe_shiftedUnit]

def pinnedEntire : EntireFactor i.pair where
  val := D.pinnedUnit q i j
  mero := by
    simp only [coe_pinnedUnit]
    exact D.correction_entire q i j

theorem pinnedEntire_mul :
    (fun t => ((D.pinnedEntire q i j).val t : ℂ) * D.multiplier.scalar i j t) =
    directionMultiplier (D.pinnedFactor q) i j := by
  simp only [pinnedEntire, coe_pinnedUnit]
  exact D.correction_mul q i j

theorem pinnedUnit_apply (t : S.ComplexDual) :
    D.pinnedUnit q i j (i.lift.parameter t) =
      ∏ α ∈ (labeling S).crossings i j, q α * (D.blocks α).shiftedUnit (t (D.axis α)) := by
  unfold pinnedUnit
  refine Finset.prod_congr rfl fun α _ => ?_
  change q α * (D.blocks α).shiftedUnit (t (i.lift.split (i.lift.split.symm _))) = _
  rw [LinearEquiv.apply_symm_apply]

/-- The finite determinant and constant-factor product on the returning directions. -/
def returnScalar : ℂˣ :=
  ∏ α ∈ (labeling S).returns i j k, q α * q (-α) * (D.blocks α).detMinusOne

def ReturnScales : Prop :=
  ∀ α ∈ (labeling S).returns i j k, (D.blocks α).SelfDualScales

theorem pinnedUnit_mul {l : CompactLabel S} (hl : (labeling S).pos k = (labeling S).pos l)
    (hs : D.ReturnScales i j k) (t : S.ComplexDual) :
    D.pinnedUnit q i j (i.lift.parameter t) * D.pinnedUnit q j k (j.lift.parameter t) =
      D.pinnedUnit q i l (i.lift.parameter t) * D.returnScalar q i j k := by
  have he : (labeling S).crossings i k = (labeling S).crossings i l := by
    ext α
    rw [RootArrangement.Labeling.mem_crossings, RootArrangement.Labeling.mem_crossings, hl]
  rw [pinnedUnit_apply, pinnedUnit_apply, pinnedUnit_apply,
    (labeling S).prod_crossings_returns i j k, he, returnScalar]
  congr 1
  refine Finset.prod_congr rfl fun α hα => ?_
  have hi := ((labeling S).mem_returns i j k).mp hα
  have ha := ((labeling S).chamber i).subset hi.1.1
  rw [D.axis_neg α ha, map_neg, D.blocks_neg α ha, mul_mul_mul_comm,
    ArchimedeanFactors.WallSpectrum.shiftedUnit_pair (hs α hα)]

theorem pinnedUnit_mul_of_zero {l : CompactLabel S}
    (hl : (labeling S).pos k = (labeling S).pos l) (hs : D.ReturnScales i j k)
    (c : ℂˣ) (h : D.pinnedUnit q i j 0 * D.pinnedUnit q j k 0 = D.pinnedUnit q i l 0 * c)
    (t : S.ComplexDual) :
    D.pinnedUnit q i j (i.lift.parameter t) * D.pinnedUnit q j k (j.lift.parameter t) =
      D.pinnedUnit q i l (i.lift.parameter t) * c := by
  have h₀ := D.pinnedUnit_mul q i j k hl hs 0
  have hz (m : CompactLabel S) : m.lift.parameter 0 = 0 := map_zero m.lift.parameterEquiv
  rw [hz, hz] at h₀
  rw [D.pinnedUnit_mul q i j k hl hs t, mul_left_cancel (h₀.symm.trans h)]

variable (B : RootBases S) {r : ℝ≥0} (hr : r ≠ 0)
  (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
  (hc : B.CartanPaired) (ht : D.TraceAxes) (tests : D.WallTests B r σ)
  (ha : a.rep ∈ R.maximalCompact) (hb : b.rep ∈ R.maximalCompact)
  (hw : w.rep ∈ R.maximalCompact)
  (e : RightDefect σ (a.inverseLift.ratio b) w)
  {I : a.IntegralData} {J : b.IntegralData} {K : w.IntegralData}
  (hI : I.Matches (B.rootVolume r a a)
    (directionMultiplier (D.pinnedFactor q) (baseLabel S) (atLift a ha)))
  (hJ : J.Matches (B.rootVolume r (a.inverseLift.ratio b) b)
    (directionMultiplier (D.pinnedFactor q) (atLift a ha) ((atLift a ha).follow b hb)))
  (hK : K.Matches (B.rootVolume r w w)
    (directionMultiplier (D.pinnedFactor q) (baseLabel S) (atLift w hw)))
  (hs : D.ReturnScales (baseLabel S) (atLift a ha) ((atLift a ha).follow b hb))

include hr hi hu hc ht tests hI hJ hK

private theorem pinnedIntegralProduct_aux
    (he : ∀ t, D.pinnedUnit q (baseLabel S) (atLift a ha) t *
      D.pinnedUnit q (atLift a ha) ((atLift a ha).follow b hb) (a.parameter t) =
      D.pinnedUnit q (baseLabel S) (atLift w hw) t * e.scalar) :
    IntegralData.ProductLaw σ I J K := by
  refine D.productLaw B hr hi hu hc ht tests ha hb hw e
    (D.pinnedEntire q (baseLabel S) (atLift a ha))
    (D.pinnedEntire q (atLift a ha) ((atLift a ha).follow b hb))
    (D.pinnedEntire q (baseLabel S) (atLift w hw)) ?_ ?_ ?_ he
  · rw [← pinnedEntire_mul] at hI
    exact hI
  · rw [← pinnedEntire_mul] at hJ
    exact hJ
  · rw [← pinnedEntire_mul] at hK
    exact hK

include hs

/-- The determinant comparison on the returning directions suffices. -/
theorem pinnedIntegralProduct
    (he : D.returnScalar q (baseLabel S) (atLift a ha) ((atLift a ha).follow b hb) = e.scalar) :
    IntegralData.ProductLaw σ I J K := by
  refine D.pinnedIntegralProduct_aux q B hr hi hu hc ht tests ha hb hw e hI hJ hK ?_
  intro t
  rw [← he]
  exact D.pinnedUnit_mul q (baseLabel S) (atLift a ha) ((atLift a ha).follow b hb)
    (l := atLift w hw) (e.same (ha := ((atLift a ha).follow b hb).compact) (hb := hw)) hs t

/-- It also suffices to compare the three units at zero twist. -/
theorem pinnedIntegralProduct_of_zero
    (he : D.pinnedUnit q (baseLabel S) (atLift a ha) 0 *
      D.pinnedUnit q (atLift a ha) ((atLift a ha).follow b hb) 0 =
      D.pinnedUnit q (baseLabel S) (atLift w hw) 0 * e.scalar) :
    IntegralData.ProductLaw σ I J K := by
  refine D.pinnedIntegralProduct_aux q B hr hi hu hc ht tests ha hb hw e hI hJ hK ?_
  exact D.pinnedUnit_mul_of_zero q (baseLabel S) (atLift a ha) ((atLift a ha).follow b hb)
    (l := atLift w hw) (e.same (ha := ((atLift a ha).follow b hb).compact) (hb := hw)) hs e.scalar he

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
