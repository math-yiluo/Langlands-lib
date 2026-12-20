import Langlands.Endoscopy.Weighted.PairedLocalMass
import Langlands.Endoscopy.Weighted.TorusClassCount
import Langlands.Endoscopy.Weighted.OrbitCosets

/-! # Coset formula for a positive-normalized ordinary row -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel Nonstandard LieSumData
open Langlands.Ngo.Nonstandard
open scoped NNReal ENNReal CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffine T.X.left]

/-- A single rational class suffices to recover a finite, strictly positive
mass from the induced Haar measures. -/
theorem LieSumData.InducedByTorus.exists_positive_mass {D : LieSumData F}
    {m : D.Measures} {f : D.TorusIdentifications T} {dt : pointMeasure T}
    (hf : InducedByTorus f dt m) (hT : IsTorus T.toGrp) (c : D.C) :
    ∃ a : ℝ≥0, 0 < a ∧ dt (torusPositive T hT : Set (rationalPoints T.toGrp)) = ↑a := by
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  let P := torusPositive T hT
  obtain ⟨ho, hp, -⟩ := torusPositive_properties T hT
  have hc : IsCompact (P : Set (rationalPoints T.toGrp)) :=
    isCompact_iff_compactSpace.mpr hp.compactSpace
  have hu : IsOpen (D.positiveSet c) := by
    rw [D.positiveSet_eq hT f c]
    exact ho.preimage (f c).symm.continuous
  have hk : IsCompact (D.positiveSet c) := by
    rw [D.positiveSet_eq hT f c]
    exact (f c).symm.toHomeomorph.isCompact_preimage.mpr hc
  have hn : (D.positiveSet c).Nonempty := by
    rw [D.positiveSet_eq hT f c]
    exact ⟨1, show (f c).symm 1 ∈ P by rw [map_one]; exact P.one_mem⟩
  rw [← hf.positive_mass hT c]
  exact ⟨_, ENNReal.toNNReal_pos (hu.measure_pos (m.dt c) hn).ne' hk.measure_ne_top,
    (ENNReal.coe_toNNReal hk.measure_ne_top).symm⟩

namespace LocalLieFamily
variable {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
  (U : LocalLieFamily C e) (b : RegularParameter π ρ S)

/-- Use the stabilizer chart to select the maximal compact subgroup. -/
def torusCosets (c : (U.family.data b).C) (hc : U.ClosedOrbit b c)
    (f : (U.family.data b).TorusIdentifications T) (hT : IsTorus T.toGrp) :
    (U.family.data b).UnitCosets c := by
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  have : Smooth T.toGrp.X.hom := hT.smooth
  refine U.unitCosets b c hc (compactStabilizer f c) ?_ ?_
  · exact (f c).symm.toHomeomorph.isCompact_preimage.mpr (torusNormKernelCompactness F T.toGrp hT)
  · intro J hj
    apply Subgroup.map_le_iff_le_comap.mp
    exact compactSubgroup_le_rationalCommonNormKernel T.toGrp _ (hj.image (f c).symm.continuous)

/-- The torus quotient order occurs once, outside the sum of discriminant-weighted
counts. The formula includes the case of an empty rational class set. -/
theorem positiveValue_eq_count (hc : ∀ c, U.ClosedOrbit b c)
    {f : (U.family.data b).TorusIdentifications T} {dt : pointMeasure T}
    (hf : InducedByTorus f dt (U.family.measures b)) (hT : IsTorus T.toGrp) :
    letI := Fintype.ofFinite (U.family.data b).C
    (U.family.data b).positiveValue (U.family.measures b) =
      (compactOrder T hT : ℂ)⁻¹ * ∑ c, (lieDiscriminantFactor F ((U.family.data b).point c) : ℂ) *
        (U.torusCosets b c (hc c) f hT).count := by
  cases isEmpty_or_nonempty (U.family.data b).C with
  | inl h => simp [positiveValue, value, lieClassSum]
  | inr h =>
    obtain ⟨a, ha, hm⟩ := hf.exists_positive_mass hT h.some
    exact (positiveValue_eq fun c => (hf.positive_mass hT c).trans hm).trans
      (torusClassCount_local U b hf hT ha hm).symm

end LocalLieFamily
end Langlands.Endoscopy.Weighted
