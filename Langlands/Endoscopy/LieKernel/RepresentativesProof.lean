import Langlands.Endoscopy.LieKernel.ToralRepsProof

/-! # Finite rational orbit presentations for the kernel comparisons: proof -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.RationalLie
open Langlands.Endoscopy.Weighted.GeometricLie Langlands.Endoscopy.StableOrbit
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.LieKernel.Instances

namespace Langlands.Endoscopy.LieKernel

universe u

namespace RepresentativesProof

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]

/-- The rational classes inside the geometric orbit of `x`, in the universe of the
base field. -/
private abbrev stableClassIndices (x : Space G) :=
  RationalClasses (Points K G) (extend K G x)

/-- The descended endpoint of the chosen transporter of a rational class. -/
private def stableClassPoint [LocallyOfFiniteType G.X.hom] [IsGalois F K] (x : Space G)
    (c : stableClassIndices K G x) : Space G :=
  endpoint K G x (classTransporter (Points K G) (extend K G x) c)

/-- Over a Galois extension, the descended class points represent the rational
orbits in the geometric class of `x`. -/
private theorem stableClassPoint_representatives [LocallyOfFiniteType G.X.hom] [IsGalois F K]
    (x : Space G) :
    LieOrbitRepresentatives (rationalPoints G) (stable G K x) (stableClassPoint K G x) := by
  let tr := classTransporter (Points K G) (extend K G x)
  constructor
  · intro c
    exact ⟨(tr c).val, (extend_endpoint K G x (tr c)).symm⟩
  · rintro y ⟨g, hg⟩
    change g • (extend K G x).val = (extend K G y).val at hg
    let t : Transporter (Points K G) (extend K G x) :=
      ⟨g, by rw [hg]; exact (extend K G y).property⟩
    have hy : endpoint K G x t = y :=
      (fixedEquiv K G).injective (Subtype.ext ((extend_endpoint K G x t).trans hg))
    let c := rationalClass _ _ t
    refine ⟨c, ?_⟩
    rw [← hy]
    exact (rationalClass_eq_iff K G x t (tr c)).mp (rationalClass_classTransporter c).symm
  · intro i j h
    have he := (rationalClass_eq_iff K G x (tr j) (tr i)).mpr h
    simpa only [tr, rationalClass_classTransporter] using he.symm

end RepresentativesProof

open RepresentativesProof in
/-- The rational points of a regular geometric Lie class have a finite transversal of
their rational orbits, in every universe. -/
theorem stableReps : StableRepsStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ G _ _ x hx
  obtain ⟨-, T, j, hT, hj⟩ := hx
  have hd := (LocalDuality.torusDuality F K T hT.1).1
  have hfin := ((GeometricLie.weight (K := K) G x T j hj).2 hd).1
  let := Fintype.ofFinite (stableClassIndices K G x)
  let e := Fintype.equivFin (stableClassIndices K G x)
  exact ⟨⟨Fintype.card (stableClassIndices K G x), stableClassPoint K G x ∘ e.symm,
    ToralRepsProof.reps_comp (stableClassPoint_representatives K G x) e.symm⟩⟩

/-- Both finite orbit presentations used with the ordinary and nonstandard kernel
comparisons. -/
theorem representatives : RepresentativesStatement.{u} := ⟨stableReps, toralReps⟩

end Langlands.Endoscopy.LieKernel
