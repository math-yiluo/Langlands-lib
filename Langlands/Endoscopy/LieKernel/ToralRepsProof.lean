import Langlands.Endoscopy.LieKernel.Representatives
import Langlands.Endoscopy.LieKernel.DiscriminantRatioProof
import Langlands.Endoscopy.Weighted.RegularToralStabilizerProof
import Langlands.Endoscopy.Weighted.RegularLieRepresentativesProof
import Langlands.Endoscopy.Weighted.StableToralClassProof

/-! # Finite rational orbit presentations of regular toral classes: proof -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.RationalLie
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.LieKernel.Instances

namespace Langlands.Endoscopy.LieKernel.ToralRepsProof

set_option backward.isDefEq.respectTransparency false

/-- A transversal of a union of orbits stays a transversal after reindexing by an
equivalence. -/
theorem reps_comp {R V I J : Type*} [Group R] [MulAction R V] {C : Set V} {X : I → V}
    (h : LieOrbitRepresentatives R C X) (e : J ≃ I) :
    LieOrbitRepresentatives R C (X ∘ e) where
  mem j := h.mem (e j)
  covers x hx := by
    obtain ⟨i, hi⟩ := h.covers x hx
    exact ⟨e.symm i, by simpa using hi⟩
  separates i j hij := e.injective (h.separates (e i) (e j) hij)

end ToralRepsProof

/-- Every rational point of a regular toral class is regular, and a nonempty such
class has a finite transversal of its rational orbits. -/
theorem toralReps : ToralRepsStatement := by
  intro F K _ _ _ _ _ _ _ _ _ A X hX
  have hreg : ∀ x ∈ stableToralClass A.pin X, Regular A.group x := fun x hx => by
    refine ⟨fun h0 => ?_, (regularToralStabilizer A.pin X hX x hx).1⟩
    have h := DiscriminantRatioProof.algebraMap_discriminant A.pin hX hx
    rw [h0, map_zero] at h
    exact hX.rootProduct_ne_zero h.symm
  refine ⟨hreg, fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨hfin, hreps⟩ := regularLieRepresentatives (K := K) A.group x (hreg x hx).2
  have hC : {y | LieConjugateOver K x y} = stableToralClass A.pin X := by
    ext y
    exact (((stableToralClassRational A.pin X hX).2.2 x hx).1 y).symm
  let := Fintype.ofFinite (lieClassIndices K A.group x)
  let e := Fintype.equivFin (lieClassIndices K A.group x)
  refine ⟨⟨Fintype.card (lieClassIndices K A.group x), lieClassPoint K A.group x ∘ e.symm, ?_⟩⟩
  rw [← hC]
  exact ToralRepsProof.reps_comp hreps e.symm

end Langlands.Endoscopy.LieKernel
