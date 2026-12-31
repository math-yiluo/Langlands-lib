import Langlands.Endoscopy.LieGlobal.StableCovolume
import Langlands.Endoscopy.LieGlobal.AdelicTransportProof
import Langlands.Endoscopy.LieGlobal.ToralRegularityProof
import Langlands.Endoscopy.LieGlobal.ToralDescentProof
import Langlands.Endoscopy.LieGlobal.LieOrbitalProof
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerQuotient

/-! # Transporting the two quotient measures for a regular orbital integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme QuotientIntegration BaseChange
  Weighted.RationalLie

universe u

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {n : ℕ} {X Y : Additive (lieKernel G k)}

set_option maxHeartbeats 800000 in
/-- Any isomorphism of the two pairs of groups gives the measure comparison
when the target has torus centralizer. -/
theorem transportOrbitalMeasures (hG : IsConnectedReductive G) (c : Lie.FiniteCoordinates G n)
    (hY : RegularTorus Y) (E : adelicLieStabilizer X ≃ₜ* adelicLieStabilizer Y)
    (hE : ∀ x : adelicLieStabilizer X,
      x.val ∈ principalLieStabilizer X ↔ (E x).val ∈ principalLieStabilizer Y)
    (M : LieOrbitalMeasures X) :
    ∃ N : LieOrbitalMeasures Y,
      N.stabilizer = M.stabilizer.map E ∧ N.rational Set.univ = M.rational Set.univ := by
  let C := adelicLieStabilizer Y
  let D := (principalLieStabilizer X).subgroupOf (adelicLieStabilizer X)
  let D' := (principalLieStabilizer Y).subgroupOf C
  have hd : D.map E.toMonoidHom = D' := by
    ext y
    obtain ⟨x, rfl⟩ := E.surjective y
    rw [Subgroup.mem_map]
    exact ⟨fun ⟨z, hz, he⟩ => (hE x).mp (E.injective he ▸ hz),
      fun hx => ⟨x, (hE x).mpr hx, rfl⟩⟩
  let eQ := LeftCosetSpace.congrHomeomorph D D' E hd
  let μC : Measure C := M.stabilizer.map E
  let ρ := M.rational.map eQ
  have hρ : IsCompatible D' μC Measure.count ρ :=
    isCompatible_map_count E hd M.stabilizer M.rational M.rational_compatible
  have hC := isClosed_adelicLieStabilizer c Y
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : SecondCountableTopology C :=
    TopologicalSpace.Subtype.secondCountableTopology (C : Set (normOneSubgroup k G))
  let : (Measure.haar : Measure (normOneSubgroup k G)).IsMulRightInvariant :=
    normOneHaarRightInvariant k G hG.smooth hG.connectedSpace
  let := M.rightInvariant
  let := M.finiteOnCompacts
  let := M.openPos
  let hr : μC.IsMulRightInvariant := isMulRightInvariant_map E M.stabilizer
  let hf : IsFiniteMeasureOnCompacts μC := ⟨fun S hS => by
    change M.stabilizer.map E.toHomeomorph S < _
    rw [Measure.map_apply E.continuous.measurable hS.measurableSet]
    exact (E.toHomeomorph.isCompact_preimage.mpr hS).measure_lt_top⟩
  let hp : μC.IsOpenPosMeasure := E.continuous.isOpenPosMeasure_map E.surjective
  let hl : μC.IsMulLeftInvariant := ⟨fun x => by
    rw [show (fun y : C => x * y) = fun y => y * x from
      funext fun y => (toral_of_regular hY).commute x y, map_mul_right_eq_self]⟩
  let : μC.IsHaarMeasure := ⟨⟩
  obtain ⟨ν, hν⟩ := compatibleMeasureExists C hC Measure.haar μC
  refine ⟨⟨μC, hr, hf, hp, ν, ρ, hν, hρ⟩, rfl, ?_⟩
  change M.rational.map eQ Set.univ = _
  rw [Measure.map_apply eQ.continuous.measurable MeasurableSet.univ, Set.preimage_univ]

theorem stableCovolume : StableCovolumeStatement.{u} := by
  intro k _ _ K _ _ _ G _ _ hG n c X Y hX hY h
  obtain ⟨E, hE⟩ := adelicTransport_of_regular K hX hY h
  exact ⟨E, hE, transportOrbitalMeasures hG c hY E hE⟩

end Langlands.Endoscopy.LieGlobal
