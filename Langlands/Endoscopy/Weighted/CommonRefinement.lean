import Langlands.Endoscopy.Weighted.CommonShift
import Langlands.Endoscopy.Weighted.ShiftedOrbit
import Langlands.Endoscopy.Weighted.TwistEmbedding

/-! # Common refined classes in the original twisted Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 1200000

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

/-- The numbering of the twists used in the component count. -/
abbrev Twists := Fin (Nat.card (DiagramSurvivors Q.point.twist D₀.t))

/-- The larger neutral centralizer in the original rational Levi. -/
def neutral (i : D₀.Twists) : rationalPoints n.group →* P.R.G :=
  B₀.levi.f.comp (rationalPoints.map ((D₀.model (D₀.z i)).corrected A.right))

theorem neutral_injective (i : D₀.Twists) : Function.Injective (D₀.neutral i) := by
  have := (D₀.model (D₀.z i)).corrected_mono A.right
  exact B₀.levi.injective.comp (fun _ _ he => (cancel_mono
    ((D₀.model (D₀.z i)).corrected A.right).hom.hom).mp he)

theorem neutral_range (i : D₀.Twists) : (D₀.neutral i).range = D₀.family.classes.N i := by
  have : IsAffine n.group.X.left := isAffine_of_isAffineHom n.group.X.hom
  have : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
  rw [neutral, ← MonoidHom.map_range, (D₀.model (D₀.z i)).corrected_range A.right]
  exact (D₀.family.groups i).2.symm

/-- Factor the same subgroup through the intersected centralizer model
of the translated origin. -/
theorem neutral_factor (i : D₀.Twists) :
    let E := D₀.model (D₀.z i)
    D₀.neutral i = (B₀.levi.f.comp (rationalPoints.map E.j)).comp
      (rationalPoints.map (A.right.hom ≫ E.q.hom)) := by
  let E := D₀.model (D₀.z i)
  have he : E.corrected A.right = (A.right.hom ≫ E.q.hom) ≫ E.j := by
    rw [DiagramIntegralTwist.corrected, Category.assoc, Category.assoc, E.square]
  change B₀.levi.f.comp (rationalPoints.map (E.corrected A.right)) = _
  rw [he]
  ext x
  simp only [E, MonoidHom.comp_apply, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

/-- The rational Levi acting on the ordinary representatives. -/
def smaller (i : D₀.Twists) : rationalPoints D₀.lower.group →* P.R.G :=
  (D₀.neutral i).comp (rationalPoints.map D₀.shift.face.incl)

theorem smaller_injective (i : D₀.Twists) : Function.Injective (D₀.smaller i) := by
  have := D₀.shift.face.centralizer.1
  exact (D₀.neutral_injective i).comp (fun _ _ he =>
    (cancel_mono D₀.shift.face.incl.hom.hom).mp he)

theorem smaller_le (i : D₀.Twists) : (D₀.smaller i).range ≤ D₀.family.classes.N i := by
  rw [← D₀.neutral_range i]
  rintro _ ⟨x, rfl⟩
  exact ⟨rationalPoints.map D₀.shift.face.incl x, rfl⟩

/-- A single projection and shift for every surviving twist. -/
structure Refined extends D₀.Shift where
  projection : toShift.shifted.Projection

theorem exists_refined (hb : IsQuasiSplit b₀.group) : Nonempty D₀.Refined := by
  obtain ⟨a⟩ := D₀.exists_shift hb
  obtain ⟨p⟩ := a.shifted.exists_projection
  exact ⟨a, p⟩

namespace Refined
variable {D₀} (J : D₀.Refined)

/-- The ordinary representatives are taken from the same classes used
by the integral Jordan family. -/
def refinement (i : D₀.Twists) : SCRefinement.{a,0,0} P.R.G D₀.Classes :=
  J.projection.refinementAt (D₀.smaller i) J.toShift.base_eq (D₀.smaller_injective i)

theorem subgroup (i : D₀.Twists) :
    (J.refinement i).incl.range ≤ D₀.family.classes.N i := D₀.smaller_le i

theorem levi (i : D₀.Twists) : (J.refinement i).incl.range ≤ P.M := by
  apply (J.subgroup i).trans
  rw [← D₀.neutral_range i, ← B₀.levi.image]
  rintro _ ⟨x, rfl⟩
  exact ⟨rationalPoints.map ((D₀.model (D₀.z i)).corrected A.right) x, rfl⟩

abbrev Index := ShiftedClass.Projection.Indices J.toShift.shifted D₀.x

def point : J.Index → D₀.upper.lie := J.projection.point D₀.x

theorem finite_index : Finite J.Index := by
  let i : D₀.Twists := ⟨0, D₀.family.classes.pos⟩
  let : Finite D₀.Classes := D₀.family.finite
  exact inferInstanceAs (Finite (Σ q, (J.refinement i).orbit q))

theorem reps : LieOrbitRepresentatives (rationalPoints D₀.upper.group)
    (D₀.face.small.classOf B₀.parameter.q.1) J.point := by
  rw [J.toShift.stable_eq]
  exact J.projection.cover_reps J.toShift.base_eq

def presentation (i : D₀.Twists) : J.toShift.shifted.Presentation (J.refinement i) (fun y => y) :=
  J.projection.presentationAt (D₀.smaller i) J.toShift.base_eq (D₀.smaller_injective i)

theorem point_eq (i : D₀.Twists) (c : J.Index) :
    J.point c = scOrbitPoint (J.refinement i).π (J.refinement i).pr (J.refinement i).X c := rfl

theorem shifted (i : D₀.Twists) (c : J.Index) :
    D₀.shift.small.shift J.Z₀ (J.point c) =
      (scOrbitTransporter (J.refinement i).π ((J.refinement i).X c.1) c.2)⁻¹ •
        (J.refinement i).X c.1 := J.projection.shift_pointAt J.toShift.base_eq c

end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
