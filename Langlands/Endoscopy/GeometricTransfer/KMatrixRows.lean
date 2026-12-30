import Langlands.Endoscopy.GeometricTransfer.KCosetRows
import Langlands.Endoscopy.GeometricTransfer.KCompatibleDatum
import Langlands.Endoscopy.GeometricTransfer.KCommonRoot
import Langlands.Endoscopy.GeometricTransfer.KBoundedInverse

/-! # Selection of real transfer rows from compatible elliptic data -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer RealPhase RealCycles

namespace KDiagram.OrbitRows
open KFrame KOrbital Transfer
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable
variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} {p : K.points}
  {m : RegularModel (K.θ p.1) p.2} {hθ : FiniteGeometricOuterOrder (K.θ p.1)}
  {I J : Type} {a : I → Column K} {δ : J → Z.RegularRow R}
  (B : Z.OrbitRows R p m hθ a δ) (E : m.EnclosingTorus)
local notation "P" => (enclosingPresentation m hθ E)
local notation "F" => (coverLiftMap m hθ E)
local notation "D" => (fullCoordinates m hθ)
variable {B E}
private local instance : Module.Free ℤ (Additive (moduleOf E.T)) := (moduleOf_lattice E.maximal.1).1
private local instance : Module.Finite ℤ (Additive (moduleOf E.T)) := (moduleOf_lattice E.maximal.1).2
private local instance : Module.Free ℤ (Additive (P).r.ker) :=
  (subgroup_lattice (P).r.ker (moduleOf_lattice E.maximal.1)).1
private local instance : Module.Finite ℤ (Additive (P).r.ker) :=
  (subgroup_lattice (P).r.ker (moduleOf_lattice E.maximal.1)).2
private local instance : Module.Free ℤ (Additive (moduleOf (torusChoice m E).scTorus)) :=
  (moduleOf_lattice (torusChoice m E).scPreimage_isTorus).1
private local instance : Module.Finite ℤ (Additive (moduleOf (torusChoice m E).scTorus)) :=
  (moduleOf_lattice (torusChoice m E).scPreimage_isTorus).2

namespace CoverColumns
variable (W : CoverColumns m hθ E a)
open Langlands.Weil.Archimedean Parameter Presentation.Difference
variable {L : Langlands.Endoscopy.Data.TwistedMatrixLGroup RealWeil}
  {α : RealWeil → ComplexGL L.n}
variable {X : (enclosingPresentation m hθ E).Difference}
local notation "Datum" => Langlands.Endoscopy.Data.EndoscopicDatum L α

/-- The base row belongs to a compatible datum, and the family realizes every
compatible elliptic datum up to torus equivalence. -/
def MatrixRows (T : X.MatrixTorus L) (Q : ReferenceSection L (P).source T.u T.θ)
    (b : Z.OrbitRows R p m hθ a δ) (s : Bool) (G : Datum) : Prop :=
  T.EllipticChart F ∧ Nonempty (T.Generators G) ∧
  W.CosetRow b s b.base X G T.u Q.n ∧
  ∀ G' : Datum, G'.IsElliptic → T.Generators G' → ∃ j, W.CosetRow b s j X G' T.u Q.n

namespace MatrixRows
variable {W} {s : Bool} {G : Langlands.Endoscopy.Data.EndoscopicDatum L α} {T : X.MatrixTorus L}

theorem selection {Q : ReferenceSection L (P).source T.u T.θ}
    (H : W.MatrixRows T Q B s G) : Nonempty (B.Selection I) := by
  obtain ⟨chart, ⟨S⟩, base, rows⟩ := H
  obtain ⟨U, hu, ht, hU⟩ := chart.normalizing Q S
  let Q' : ReferenceSection L (P).source U.torus U.θ :=
    { n := Q.n
      continuous := Q.continuous
      mem := Q.mem
      action := by rw [hu]; exact Q.action
      commute := Q.commute
      twist := by rw [hu, ht]; exact Q.twist }
  have ha : ∀ l, (X.q l).val = l / U.θ l := by rw [ht]; exact T.difference
  refine CosetRow.selection (W := W) (s := s) hU Q' ha ?_ ?_ ?_ ?_
  · rw [hu]; exact chart.kills U hu ht
  · rw [hu]; exact fun y => (chart.center y).mp
  · rw [show Q'.n = Q.n from rfl, hu]; exact base
  intro d t h
  let V := U.variedNormalizingSection X d t ha h
  have hv : V.TorusChart := ⟨hU.inj, hU.centralizer, hU.coordinate⟩
  have he := chart.isElliptic V hu ht hv
  rw [show Q'.n = Q.n from rfl, hu]
  exact ⟨chart.kills V hu ht, rows _ he (MatrixTorus.sectionGenerators V hu ht)⟩

theorem block {Q : ReferenceSection L (P).source T.u T.θ}
    (H : W.MatrixRows T Q B s G) [Fintype I] :
    ∃ (u : I ↪ J) (M : FiniteBlock I I), Function.Injective (fun i => δ (u i)) ∧
      ∀ i, Z.Presents R (δ (u i)) a M i := by
  obtain ⟨S⟩ := H.selection
  obtain ⟨M, hM⟩ := S.block (fun _ => Z.commonRoot R p.1 (δ B.base).1)
    (fun j i => Z.commonRoot_eq R _ _ (δ j) (a i))
  exact ⟨S.row, M, S.injective, hM⟩

open private norm_div_card from Langlands.Endoscopy.GeometricTransfer.KBoundedInverse

/-- Other rows need not admit changes of datum. The unused coefficients vanish. -/
theorem boundedInverse {Q : ReferenceSection L (P).source T.u T.θ}
    (H : W.MatrixRows T Q B s G) [Fintype J] (i : I) (c : K.family.Index) :
    ∃ w : J → ℂ, (∀ j, ‖w j‖ ≤ Z.inverseBound R δ (a i)
      (fun j => Z.commonRoot R c (δ j).1) j) ∧ Z.Recovers R δ (a i) w := by
  have := finite_classSubgroup m hθ
  have : Finite I := Finite.of_injective B.coord B.coord.injective
  let := Fintype.ofFinite I
  obtain ⟨u, M, _, hM⟩ := H.block
  let w (j : J) : ℂ := if j ∈ Set.range u then
      (columnIndex C (a i) : ℂ) * (Fintype.card I : ℂ)⁻¹ *
        (Z.commonRoot R c (δ j).1 : ℂ)⁻¹ * (Z.rowFactor R (δ j) (a i))⁻¹ else 0
  refine ⟨w, fun j => ?_, fun L ht x => ?_⟩
  · by_cases hj : j ∈ Set.range u
    · rw [show w j = _ from ite_eq_left hj]
      exact norm_div_card (Fintype.card I) (Fintype.card_pos_iff.mpr ⟨i⟩) _ _ _
    · rw [show w j = 0 from ite_eq_right hj, norm_zero]
      exact norm_nonneg _
  · let f (k : I) := (KOrbital.invariant C).tests.eval (a k) x
    refine (congrFun (M.left f).symm i).trans ?_
    refine Fintype.sum_of_injective u u.injective _ _ ?_ ?_
    · intro j hj
      rw [show w j = 0 from ite_eq_right hj, zero_mul]
    · intro k
      have he : (Z.upper (δ (u k)).1).orbital.tests.eval (δ (u k)).2.val (L (δ (u k)).1 x) =
          M.forward f k := (Z.enumerates R (hM k)).eval (ht _) x
      obtain ⟨h₁, h₂, h₃⟩ := (hM k).2.2 i
      rw [he, FiniteBlock.inverseCoeff, h₁, h₂, h₃, ← Z.commonRoot_eq R c (δ (u k)).1]
      exact congrArg (fun z => z * M.forward f k)
        (ite_eq_left (show u k ∈ Set.range u from ⟨k, rfl⟩)).symm

end MatrixRows
end CoverColumns
end KDiagram.OrbitRows
end Langlands.Endoscopy.GeometricTransfer
