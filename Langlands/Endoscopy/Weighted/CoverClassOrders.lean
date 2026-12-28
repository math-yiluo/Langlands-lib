import Langlands.Endoscopy.Weighted.CoverStabilizerOrders
import Langlands.Endoscopy.Weighted.CoverTorusProduct

/-! # Compact orders of the tori of a regular class -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted
open GroupScheme MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace RationalLie
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {x : Space G}

/-- A chosen algebraic torus representing the full Lie element centralizer. -/
structure StabilizerTorus (x : Space G) where
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  incl : torus.toGrp ⟶ G
  maximal : IsMaximalTorus incl
  represents : (Lie.elementCentralizer G x.toMul).IsRepresentedBy incl

namespace StabilizerTorus
variable (D : StabilizerTorus x)

instance : IsAffine D.torus.X.left :=
  SplittingAssembly.isAffine_of_isTorus _ D.maximal.1

def ofRegular (h : RegularTorus x) : StabilizerTorus x := by
  apply Classical.choice
  obtain ⟨T,t,ht,hr⟩ := h.2
  exact ⟨⟨T,t,ht,hr⟩⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

def order : ℕ := LieSumData.compactOrder D.torus D.maximal.1

omit [IsAffineHom G.X.hom] in
theorem order_pos : 0 < D.order := LieSumData.compactOrder_pos D.maximal.1

variable [LocallyOfFiniteType G.X.hom]

def points : rationalPoints D.torus.toGrp ≃ₜ* stabilizer (rationalPoints G) x :=
  ((stabilizerStatement G x).2 D.incl D.maximal.2.1 D.represents).choose

theorem points_apply (z : rationalPoints D.torus.toGrp) :
    (D.points z).val = rationalPoints.map D.incl z :=
  ((stabilizerStatement G x).2 D.incl D.maximal.2.1 D.represents).choose_spec z

end StabilizerTorus
end RationalLie

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital CharZeroLocalField

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}

theorem CentralizerCover.TorusModel.power_reduction (D : Cv.TorusModel) :
    ∃ E : CoverReduction (Cv.πD ≫ Cv.d) C.model D.S, Nonempty E.PowerData := by
  have : CharZero F := T.charZero
  exact exists_power_reduction Cv.isCover C.reductive D.reductive D.hom P.bound

namespace CentralizerArrangement.CoverCells.Heights.Measures.ClassChart

attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
  centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel

variable {X₀ : Cv.Representatives.{0,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,0,w',0} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {y : Fin n} {x : J y} (R : ClassChart B₀ y x) {D : Cv.TorusModel}
  (A : CentralizerArrangement.{0,v,w,w'} L)
  {E : CoverReduction (Cv.πD ≫ Cv.d) C.model D.S} (hE : E.PowerData)

include hE in
/-- Any algebraic representatives of the two centralizers give this same quotient. -/
theorem classMass_orders (c : (B₀.R y).orbit x)
    (V : StabilizerTorus R.Y) (W : StabilizerTorus (X₀.image (label B₀ y x c))) :
    R.classMass A = (LieSumData.compactOrder E.centerTorus E.torus : ℝ≥0) *
      W.order / V.order := by
  let j₀ := rationalPoints.map (Cv.πD ≫ Cv.d)
  let : j₀.range.Normal := (coverGroup A Cv).1
  obtain ⟨p,hp⟩ := D.exists_projection coverLieProjection
  have hs := chart_stabilizer B₀ y x R.r R.Y hp R.lifts c
  have hc (g t : rationalPoints P.D) : g * t * g⁻¹ * t⁻¹ ∈ j₀.range :=
    Cv.isCover.exists_comp_eq_commutator g t
  have hz : E.O.integralPoints.map (rationalPoints.map E.z) ≤
      (R.units c).U.map (stabilizer (rationalPoints P.D) R.Y).subtype := by
    rw [R.units_eq]
    exact R.center_le_compactImage E
  have he := hE.stabilizer_mass (R.units c) hs R.orbit.closed hz D.reductive
    (D.level.trans Cv.level.symm) (QuotientGroup.mk' j₀.range) (QuotientGroup.ker_mk' _) hc
    V.maximal.1 W.maximal.1 V.points W.points
  rw [R.units_eq] at he
  exact he

include hE in
/-- Equality with unit mass is exactly a natural number identity. -/
theorem classMass_one_iff (c : (B₀.R y).orbit x)
    (V : StabilizerTorus R.Y) (W : StabilizerTorus (X₀.image (label B₀ y x c))) :
    R.classMass A = 1 ↔ LieSumData.compactOrder E.centerTorus E.torus * W.order = V.order := by
  rw [R.classMass_orders A hE c V W, div_eq_iff (Nat.cast_ne_zero.mpr V.order_pos.ne'),
    one_mul, ← Nat.cast_mul, Nat.cast_inj]

include R A in
theorem upper_order_eq (c c' : (B₀.R y).orbit x)
    (W : StabilizerTorus (X₀.image (label B₀ y x c)))
    (W' : StabilizerTorus (X₀.image (label B₀ y x c'))) :
    W.order = W'.order := by
  obtain ⟨D⟩ := Cv.exists_torusModel
  obtain ⟨E,⟨hE⟩⟩ := D.power_reduction
  let V := StabilizerTorus.ofRegular R.regular
  have he := (R.classMass_orders A hE c V W).symm.trans (R.classMass_orders A hE c' V W')
  have hz : (LieSumData.compactOrder E.centerTorus E.torus : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (LieSumData.compactOrder_pos E.torus).ne'
  rw [div_left_inj' (Nat.cast_ne_zero.mpr V.order_pos.ne'), mul_right_inj' hz, Nat.cast_inj] at he
  exact he

end CentralizerArrangement.CoverCells.Heights.Measures.ClassChart
end Langlands.Endoscopy.Weighted
