import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallOverlap
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallPairing
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalGrowth

/-! # Opposite quotient coordinates and adjointness of the continued integrals -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.Archimedean Langlands.LinearLieGroup Langlands.Shimura
open _root_.MeasureTheory _root_.MeasureTheory.Measure Filter Set Function
open scoped _root_.Topology ComplexConjugate
open private dagger_mem_oppositeNilradical from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalGrowth

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v b d e

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {𝔹 : Type d} [Ring 𝔹] [Algebra ℝ 𝔹] [FiniteDimensional ℝ 𝔹]
  [TopologicalSpace 𝔹] [IsModuleTopology ℝ 𝔹] {L : Type e} [Group L]
  [TopologicalSpace L] [IsTopologicalGroup L] {S : RealReductiveGroup 𝔹 L}
  {T : ParabolicPair S} {H : P.splitPart}

theorem cartan_radical {g : G} (hg : g ∈ radical P) :
    R.cartan g ∈ P.coverNbar (MonoidHom.id G) := by
  rw [P.coverNbar_id]
  rw [radical, P.coverN_id] at hg
  suffices h : P.nilradicalSubgroup ≤ P.oppositePair.nilradicalSubgroup.comap R.cartan.toMonoidHom
    from h hg
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨Y, hY, rfl⟩
  change R.cartan (R.exp Y) ∈ P.oppositePair.nilradicalSubgroup
  have he : R.cartan (R.exp Y) = (R.exp (R.daggerLie Y))⁻¹ := by
    apply R.isEmbedding.injective
    rw [R.toUnits_cartan, R.cartanUnits_apply, map_inv, inv_inj]
    apply Units.ext
    rw [AlgebraInvolution.units_val, R.coe_toUnits_exp, involution_apply_exp, R.coe_toUnits_exp,
      R.coe_daggerLie]
  rw [he]
  exact P.oppositePair.nilradicalSubgroup.inv_mem
    (P.oppositePair.exp_mem_nilradicalSubgroup (dagger_mem_oppositeNilradical P hY))

namespace OppositeChart

variable (c : OppositeChart w H T)

def forwardClass (n : T.nilradicalSubgroup) : w.domain :=
  Quotient.mk _ (⟨_, c.forward n⟩ : radical Q)

def backwardClass (n : T.nilradicalSubgroup) : w.inverseLift.domain :=
  Quotient.mk _ (⟨_, c.backward n⟩ : radical P)

variable [MeasurableSpace T.nilradicalSubgroup]
  [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
  {μ : Measure w.domain} {η : Measure w.inverseLift.domain} {μ₀ : Measure T.nilradicalSubgroup}

/-- The quotient classes of the two opposite radicals cover the integration
spaces and carry the same radical measure to the specified measures. -/
structure Coordinates (c : OppositeChart w H T) (μ₀ : Measure T.nilradicalSubgroup)
    (μ : Measure w.domain) (η : Measure w.inverseLift.domain) : Prop where
  cartan : ∀ n : T.nilradicalSubgroup, c.ι (S.cartan n.val) = R.cartan (c.ι n.val)
  onto : Surjective c.forwardClass
  onto_reverse : Surjective c.backwardClass
  measure : MeasurePreserving c.forwardClass μ₀ μ
  measure_reverse : MeasurePreserving c.backwardClass μ₀ η

variable {c} (h : c.Coordinates μ₀ μ η) (hw : w.rep = 1)

include h hw in
theorem Coordinates.opposite : w.HasOppositeRepresentatives := by
  intro z
  obtain ⟨n, rfl⟩ := h.onto z
  refine ⟨⟨_, c.forward n⟩, rfl, ?_⟩
  rw [hw, inv_one, one_mul, mul_one]
  have hm := cartan_radical (P := P) (c.backward n)
  rw [h.cartan, R.cartan_cartan] at hm
  exact (P.coverNbar (MonoidHom.id G)).inv_mem hm

include h hw in
theorem Coordinates.opposite_reverse : w.inverseLift.HasOppositeRepresentatives := by
  intro z
  obtain ⟨n, rfl⟩ := h.onto_reverse z
  refine ⟨⟨_, c.backward n⟩, rfl, ?_⟩
  change (w.rep⁻¹)⁻¹ * (c.ι (S.cartan n.val))⁻¹ * w.rep⁻¹ ∈ _
  rw [hw, inv_one, inv_one, one_mul, mul_one, h.cartan]
  exact (Q.coverNbar (MonoidHom.id G)).inv_mem (cartan_radical (P := Q) (c.forward n))

variable [BorelSpace T.nilradicalSubgroup] [IsHaarMeasure μ₀]
  {A : w.Continuation σ μ} {B : w.inverseLift.Continuation (w.act σ) η}
  {p : ℂ → P.ComplexDual} (hp : WeylLift.CommonLine A B H p) (hσ : σ.IsUnitary)

include h hw hp hσ in
set_option maxHeartbeats 800000 in
theorem Coordinates.reflected {z : ℂ}
    (ha : p z ∈ interior {ν | Integrable (w.weight ν) μ})
    (hb : w.parameter (p (-conj z)) ∈ interior {ν | Integrable (w.inverseLift.weight ν) η}) :
    ReflectedPairing (fun u => A.value (p u))
      (fun u => w.returning (B.value (w.parameter (p u)))) z := by
  intro x y
  refine c.paired μ₀ hw hσ (by rw [hp.eval, hp.eval]) ?_ ?_ x y
  · exact radicalIntegral_of_realizes hw hσ
      (interior_subset (s := {ν | Integrable (w.weight ν) μ}) ha) (A.realizes_value ha)
      (fun n => ⟨_, c.forward n⟩) h.measure
  · intro D
    rw [w.returning_apply]
    exact radicalIntegral_of_realizes (w := w.inverseLift) (by simp [WeylLift.inverseLift, hw])
      (fun g => hσ (w.levi g))
      (interior_subset (s := {ν | Integrable (w.inverseLift.weight ν) η}) hb) (B.realizes_value hb)
      (fun n => ⟨_, c.backward n⟩) h.measure_reverse D

variable [BorelSpace w.domain] [BorelSpace w.inverseLift.domain]
  [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts η]

include h hw hp hσ in
theorem Coordinates.adjoint (hμ : w.MeasureLaw μ) (hη : w.inverseLift.MeasureLaw η)
    (hf : w.HeightAlong H) (hb : w.inverseLift.HeightAlong (w.split.symm H))
    {a : ℂ} (ha : a.re = 0) : AdjointAlong (fun u => A.value (p u))
      (fun u => w.returning (B.value (w.parameter (p u)))) a := by
  obtain ⟨t, ht⟩ := hp.overlap hμ hη (h.opposite hw) (h.opposite_reverse hw) hf hb
  apply (A.curveRegularity hσ hp.forward).adjointAlong
    (w.curveRegularity_returning B hσ hp.backward) ha (t := t)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with z hz
  exact h.reflected hw hp hσ hz.1 hz.2

end OppositeChart

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
