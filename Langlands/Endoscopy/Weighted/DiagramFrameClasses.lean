import Langlands.Endoscopy.Weighted.DiagramFrameStabilizer
import Langlands.Endoscopy.Weighted.LeviLieClassesProof

/-! # Rational class labels for the Levi inclusion in a twisted diagram -/
noncomputable section
open CategoryTheory AlgebraicGeometry MulAction
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField TwistedConjugacy RationalLie
open Langlands.Endoscopy.Weighted.Unramified

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

namespace LieOrbitRepresentatives
variable {G V I J : Type*} [Group G] [MulAction G V] {C : Set V}
  {X : I → V} {Y : J → V} (P : LieOrbitRepresentatives G C X) (Q : LieOrbitRepresentatives G C Y)

include P Q in
private theorem unique_label (i : I) : ∃! j, X i ∈ orbit G (Y j) := by
  obtain ⟨j, hj⟩ := Q.covers _ (P.mem i)
  refine ⟨j, hj, fun k hk => Q.separates k j ?_⟩
  rw [← orbit_eq_iff.mpr hk, orbit_eq_iff.mpr hj]
  exact mem_orbit_self _

/-- The label of the same orbit in the other system of representatives. -/
def relabel : I ≃ J where
  toFun i := (P.unique_label Q i).choose
  invFun j := (Q.unique_label P j).choose
  left_inv i := by
    apply (Q.unique_label P _).unique (Q.unique_label P _).choose_spec.1
    exact (orbit_eq_iff.mp (orbit_eq_iff.mpr (P.unique_label Q i).choose_spec.1).symm)
  right_inv j := by
    apply (P.unique_label Q _).unique (P.unique_label Q _).choose_spec.1
    exact (orbit_eq_iff.mp (orbit_eq_iff.mpr (Q.unique_label P j).choose_spec.1).symm)

theorem relabel_iff (i : I) (j : J) : P.relabel Q i = j ↔ X i ∈ orbit G (Y j) := by
  constructor
  · rintro rfl
    exact (P.unique_label Q i).choose_spec.1
  · exact fun h => (P.unique_label Q i).unique (P.unique_label Q i).choose_spec.1 h

end LieOrbitRepresentatives

namespace DiagramFrame.Logarithm.Parameter.Family
attribute [local instance] diagramTopology affineG
universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {P : DiagramFrame D} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma} {L : P.Logarithm I} {A : L.Parameter O δ}
  (V : A.Family) (i : V.Y) (R : A.residual.twist.Rebase (V.t i))
local notation "Ω" => SeparableClosure F
local notation "M₁" => R.twist.D

/-- Compare the actual labels in the matching pairs with the usual
quotient of rational classes based at any point in the orbit. -/
def classEquiv (x : A.orbitAt R) : A.classIndices R x ≃ V.S i :=
  letI := R.red.isAffineHom
  (A.classAt_spec R x).2.relabel (V.representatives i R)

theorem classEquiv_iff (x : A.orbitAt R) (q : A.classIndices R x) (s : V.S i) :
    letI := R.red.isAffineHom
    V.classEquiv i R x q = s ↔ A.classAt R x q ∈ orbit (rationalPoints (M₁)) (V.representative i R s) :=
  letI := R.red.isAffineHom
  (A.classAt_spec R x).2.relabel_iff (V.representatives i R) q s

include R in
theorem finite_classes : Finite (V.S i) := by
  cases isEmpty_or_nonempty (V.S i) with
  | inl he => infer_instance
  | inr h =>
    obtain ⟨s⟩ := h
    let x : A.orbitAt R := ⟨_, V.representative_mem i R s⟩
    have := (A.classAt_spec R x).1
    exact Finite.of_equiv _ (V.classEquiv i R x)

/-- A smaller split-torus Levi and a vector mapping to the rebased class. -/
structure Restriction where
  H : GroupScheme (Spec (CommRingCat.of F))
  red : IsConnectedReductive H
  T : CommGroupScheme (Spec (CommRingCat.of F))
  a : T.toGrp ⟶ R.twist.D
  split : IsSplitSubtorus a
  f : H ⟶ R.twist.D
  centralizer : (torusCentralizer a).IsRepresentedBy f
  x : Space H
  mem : letI := R.red.isAffineHom
        letI := red.isAffineHom
        Lie.targetMapLinear f F x ∈ A.orbitAt R

namespace Restriction
variable {V i R} (U : V.Restriction i R)

instance affine : IsAffineHom U.H.X.hom := U.red.isAffineHom
instance smooth : Smooth U.H.X.hom := U.red.smooth

abbrev Classes := lieClassIndices Ω U.H U.x

def point (q : U.Classes) : Space U.H := lieClassPoint Ω U.H U.x q

theorem small : LieOrbitRepresentatives (rationalPoints U.H)
    {z | LieConjugateOver Ω U.x z} U.point := lieClassPoint_representatives Ω U.H U.x

/-- The smaller representatives remain a full system in the larger group. -/
theorem large : letI := R.red.isAffineHom
    LieOrbitRepresentatives (rationalPoints (M₁)) (A.orbitAt R)
      (fun q => Lie.targetMapLinear U.f F (U.point q)) := by
  have := R.red.isAffineHom
  have := R.red.smooth
  have h := leviLieClasses (K := Ω) R.red U.a U.split U.f U.centralizer U.x
    (A.regularAt R _ U.mem)
  have he : A.orbitAt R = {v | LieConjugateOver Ω (Lie.targetMapLinear U.f F U.x) v} :=
    Set.ext (A.orbitAt_iff R _ U.mem)
  rw [he]
  exact h.2.2.2 _ _ U.small

/-- The inclusion gives the bijection to the original matching labels. -/
def equiv : U.Classes ≃ V.S i :=
  letI := R.red.isAffineHom
  U.large.relabel (V.representatives i R)

theorem equiv_iff (q : U.Classes) (s : V.S i) : letI := R.red.isAffineHom
    U.equiv q = s ↔ Lie.targetMapLinear U.f F (U.point q) ∈
      orbit (rationalPoints (M₁)) (V.representative i R s) :=
  letI := R.red.isAffineHom
  U.large.relabel_iff (V.representatives i R) q s

instance finite : Finite U.Classes := by
  have := V.finite_classes i R
  exact Finite.of_equiv _ U.equiv.symm

/-- A bijection directly between the two stable orbit quotients. -/
def quotientEquiv (z : A.orbitAt R) : U.Classes ≃ A.classIndices R z :=
  letI := R.red.isAffineHom
  U.large.relabel (A.classAt_spec R z).2

theorem quotientEquiv_iff (z : A.orbitAt R) (q : U.Classes) (r : A.classIndices R z) :
    letI := R.red.isAffineHom
    U.quotientEquiv z q = r ↔ Lie.targetMapLinear U.f F (U.point q) ∈
      orbit (rationalPoints (M₁)) (A.classAt R z r) :=
  letI := R.red.isAffineHom
  U.large.relabel_iff (A.classAt_spec R z).2 q r

end Restriction
end DiagramFrame.Logarithm.Parameter.Family
end Langlands.Endoscopy.Weighted
