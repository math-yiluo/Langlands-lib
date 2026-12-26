import Langlands.Endoscopy.Tempered.SplitOrbitIsolationStatement
import Langlands.Endoscopy.Tempered.OrbitSupportProof
import Langlands.Endoscopy.Tempered.SplitOrbitConvergenceProof
import Langlands.Endoscopy.Tempered.SplitOrbitOpenProof
import Langlands.Endoscopy.Tempered.SplitOrbitScalingProof
import Langlands.Endoscopy.Tempered.SplitCentralizerProof

/-! # A local test separating a principal orbit from all other nilpotents -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.SplitBC
open MeasureTheory MulAction QuotientIntegration ActionOrbital Tempered
  HarmonicAnalysis HarmonicAnalysis.Distribution

attribute [local instance] adjointAction

/-- A second principal orbital distribution satisfies the nilpotent
exclusion condition independently of its measure normalization. -/
theorem OtherRegular.otherNilpotent {F : Type} [Field F] [CharZero F]
    [TopologicalSpace F] [IsTopologicalRing F] {b : Family} {n : ℕ}
    {Y : lieSpace b n F} [MeasurableSpace (points b n F)]
    {μ : Measure (points b n F)} {E : Distribution (lieSpace b n F)}
    (h : OtherRegular Y μ E) : OtherNilpotent Y E := by
  obtain ⟨c, Z, hc, hz, hd, _, _, _, mν, _, _, _, _, ν, _, hE⟩ := h
  refine ⟨Z, ⟨size b n, ?_⟩, hd, mν, ν, hE⟩
  rw [hz]
  exact ((splitCentralizer F b n c hc).2.1 _).mpr le_rfl

private theorem vanishes_off_principal {F : Type} [Field F] [TopologicalSpace F]
    {b : Family} {n : ℕ} {Y : lieSpace b n F} {f : SchwartzBruhat (lieSpace b n F)}
    (hf : ∀ z ∈ Function.support f, IsNilpotent z.val → z ∈ orbit (points b n F) Y)
    {E : Distribution (lieSpace b n F)} (hE : OtherNilpotent Y E) : E f = 0 := by
  obtain ⟨Z, hZ, hd, _, ν, h⟩ := hE
  rw [h, orbitalIntegral]
  have hz : orbitFunction (points b n F) Z f = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | _ g =>
      change f (g⁻¹ • Z) = 0
      by_contra hn
      let e : Mat b n F ≃ₐ[F] Mat b n F :=
        MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct g.val⁻¹)
      obtain ⟨a, ha⟩ := mem_orbit_iff.mp (hf (g⁻¹ • Z) hn (hZ.map e))
      apply hd
      refine mem_orbit_iff.mpr ⟨a⁻¹ * g⁻¹, ?_⟩
      rw [mul_smul, inv_smul_eq_iff]
      exact ha.symm
  rw [hz]
  exact integral_zero _ _

set_option maxHeartbeats 800000 in
/-- The principal distribution with a compatible quotient measure and a
single isolating test in every neighborhood of its representative. -/
theorem splitOrbitIsolation : SplitOrbitIsolationStatement := by
  intro p _ K T F b n c hc G X Y hy H _ _ _ _ _ _ _ _ _ _ dg _ _ dh _ _ ν hν
  let _ := T.topology
  let _ := T.valuativeRel
  let _ := T.localField
  let _ : CharZero F := Algebra.charZero_of_charZero (Padic p) K.Carrier
  let _ : T2Space F := t2Space_of_finiteDimensional F F
  let _ : LocallyCompactSpace X := locallyCompactSpace_of_finiteDimensional F X
  let _ : TotallyDisconnectedSpace X :=
    (finiteDimensionalCoordinates F X).toHomeomorph.symm.totallyDisconnectedSpace
  let _ : ContinuousSMul G X := continuousAdjointAction b n F
  obtain ⟨hi, D, hD⟩ := splitOrbitConvergence T b n c hc Y hy dg dh ν hν
  obtain ⟨hfin, hinv, hs, heq, htest⟩ := orbitSupport G Y dg dh ν hν hi D hD
  refine ⟨hfin, D, hD, hinv, hs, heq, splitOrbitScaling F b n c hc Y hy dg dh ν hν D hD, ?_⟩
  intro U hu
  have hidx : ∀ j : ℕ, Y.val ^ j = 0 ↔ size b n ≤ j := by
    rw [hy]
    exact (splitCentralizer F b n c hc).2.1
  obtain ⟨a, _, _, ha⟩ := (splitOrbitOpen F b n Y hidx).1
  obtain ⟨f, hf, hsub⟩ := htest Y (mem_orbit_self Y) _ (Filter.inter_mem hu ha)
  refine ⟨f, hsub.trans Set.inter_subset_left, hf, fun E hE => vanishes_off_principal ?_ hE⟩
  intro z hz hn
  exact mem_orbit_iff.mpr ⟨a z, (hsub hz).2 hn⟩

end Langlands.Endoscopy.SplitBC
