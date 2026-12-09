import Langlands.AbelianScheme.PolarizedFiniteLevel.Data
import Langlands.AlgebraicGeometry.Picard.AmpleGraphBundle
import Langlands.AlgebraicGeometry.Picard.MumfordMapPicardClass

/-! # The Mumford map of an endomorphism graph bundle -/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules MumfordPicardClass

variable {S : Scheme.{u}} {A : AbelianScheme S} (P : Prerequisites.{u}) (W : DualWitness A)

/-- The sum of a homomorphism to the dual and its conjugate by an endomorphism and
the endomorphism's dual. This is the Mumford map of the associated graph bundle. -/
def graphMumfordHom (lam : A ⟶ W.dual P) (f : A ⟶ A) : A ⟶ W.dual P :=
  lam + f ≫ lam ≫ W.map P W f

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- If `lam` presents the Mumford map of `L`, the graph bundle presents
`lam + f ≫ lam ≫ fᵛ`. -/
theorem graphMumfordHom_mumfordPresentation
    {K : Type u} [Field K] {A : AbelianScheme (Spec (CommRingCat.of K))}
    (W : DualWitness A) (lam : A ⟶ W.dual P) (f : A ⟶ A) (L : LineBundle A.X.left)
    (B : LineBundle (Spec (CommRingCat.of K)))
    (evB : tensorObj ((Scheme.Modules.pullback (unitSection A)).obj L.obj) B.obj ≅
      structureSheaf (Spec (CommRingCat.of K)))
    (M : LineBundle A.X.left)
    (ev : tensorObj (LineBundle.normalize P.preservation A.X.hom (unitSection A)
      (unitSection_comp A) L B evB).obj.carrier M.obj ≅ structureSheaf A.X.left)
    (hlam : (groupHom lam).hom.hom =
      mumfordSchemeMapOfLineBundle P.preservation A L B evB M ev P.square W.hasDual) :
    let L' := LineBundle.graphBundle (hom f) L
    ∃ (B' : LineBundle (Spec (CommRingCat.of K)))
      (evB' : tensorObj ((Scheme.Modules.pullback (unitSection A)).obj L'.obj) B'.obj ≅
        structureSheaf (Spec (CommRingCat.of K)))
      (M' : LineBundle A.X.left)
      (ev' : tensorObj (LineBundle.normalize P.preservation A.X.hom (unitSection A)
        (unitSection_comp A) L' B' evB').obj.carrier M'.obj ≅ structureSheaf A.X.left),
      (groupHom (graphMumfordHom P W lam f)).hom.hom =
        mumfordSchemeMapOfLineBundle P.preservation A L' B' evB' M' ev' P.square W.hasDual := by
  dsimp only
  let L' := LineBundle.graphBundle (hom f) L
  let fL := (LineBundle.pullback (hom f)).obj L
  obtain ⟨B', ⟨evB'⟩⟩ := LineBundle.exists_tensorObj_iso_structureSheaf
    ((LineBundle.pullback (unitSection A)).obj L')
  obtain ⟨M', ⟨ev'⟩⟩ := LineBundle.exists_tensorObj_iso_structureSheaf
    ((RigidifiedLineBundle.forget _).obj (LineBundle.normalize P.preservation A.X.hom
      (unitSection A) (unitSection_comp A) L' B' evB'))
  refine ⟨B', evB', M', ev', ?_⟩
  let PR : Rosati.Prerequisites := ⟨P.preservation, P.composition, P.unitCoherence,
    P.associativity, P.comparison, P.symmetry, P.stability, P.square, P.universality⟩
  let WR : Rosati.DualData A := ⟨W.hasDual, W.geometry, W.inverseBundle, W.evaluation⟩
  have hD : (groupHom (W.map P W f)).hom.hom =
      dualSchemeMap homPicardZeroPullback f W.hasDual W.hasDual :=
    Over.OverMorphism.ext (W.map_hom P W f)
  have hcomp : (groupHom (f ≫ lam ≫ W.map P W f : A ⟶ W.dual P)).hom.hom =
      (groupHom f).hom.hom ≫ (groupHom lam).hom.hom ≫ (groupHom (W.map P W f)).hom.hom :=
    rfl
  change (groupHom (lam + (f ≫ lam ≫ W.map P W f))).hom.hom =
    mumfordSchemeMapOfLineBundle P.preservation A L' B' evB' M' ev' P.square W.hasDual
  apply pointClass_injective PR A WR
  rw [hom_add_eq_mul, pointClass_mul, hcomp, hD, hlam,
    pointClass_comp_mumford_comp_dual, pointClass_mumfordSchemeMapOfLineBundle,
    pointClass_mumfordSchemeMapOfLineBundle, classOf_mumfordFamily PR K A,
    classOf_mumfordFamily PR K A]
  have hcl : L'.classOf = fL.classOf + L.classOf := by
    change (LineBundle.tensor pullbackTensorComparisonIsIso fL L).classOf = _
    rw [LineBundle.classOf_tensor]
  rw [hcl]
  simp only [map_add, fL]
  have distribute {G : Type (u + 1)} [AddCommGroup G] (a b c a' b' c' : G) :
      a - b - c + (a' - b' - c') = (a' + a) - (b' + b) - (c' + c) := by
    abel
  exact distribute _ _ _ _ _ _

#print axioms graphMumfordHom_mumfordPresentation

end Langlands.AbelianScheme.PolarizedFiniteLevel
