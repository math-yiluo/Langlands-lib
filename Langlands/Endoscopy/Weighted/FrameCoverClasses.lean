import Langlands.Endoscopy.Weighted.FrameCoverInclusion
import Langlands.Endoscopy.Weighted.DiagramFrameRefinement

/-! # The class bijection on the covering Lie algebras -/
noncomputable section
open CategoryTheory AlgebraicGeometry MulAction
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField TwistedConjugacy RationalLie
open Langlands.Endoscopy.Weighted.Unramified

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 230000

namespace FrameLeviCover.Shift
variable {F : Type} [Field F] [CharZero F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {i : H ⟶ G} {B : FrameLeviCover i} {x : Space H} (S : B.Shift x)
  (K : Type) [Field K] [Algebra F K]

abbrev Points := {u : Space B.P // LieConjugateOver K S.w u}

/-- The ordinary Levi acts on the covering stable class. Read the
orbit through the equivariant injection into the ordinary Lie algebra. -/
def relation : Setoid (S.Points K) :=
  Setoid.comap (fun u => S.shift u.val) (orbitRel (rationalPoints H) (Space H))

abbrev Classes := Quotient (S.relation K)

def classOf (u : S.Points K) : S.Classes K := Quotient.mk _ u

omit [CharZero F] in
theorem classOf_iff (u v : S.Points K) : S.classOf K u = S.classOf K v ↔
    S.shift v.val ∈ orbit (rationalPoints H) (S.shift u.val) := by
  rw [eq_comm, classOf, classOf, Quotient.eq]
  rfl

theorem action_iff [LocallyOfFiniteType H.X.hom] (u v : S.Points K) : letI := B.action
    S.classOf K u = S.classOf K v ↔ ∃ g : rationalPoints H, g • u.val = v.val := by
  let _ := B.action
  rw [S.classOf_iff, mem_orbit_iff]
  exact exists_congr fun g => by rw [← S.equivariant, S.injective.eq_iff]

variable [IsAlgClosure F K] [LocallyOfFiniteType H.X.hom] {J : Type} {X : J → Space H}
  (P : LieOrbitRepresentatives (rationalPoints H) {u | LieConjugateOver K x u} X)

def atLabel (q : J) : S.Points K :=
  ⟨((S.stable K).surjOn (P.mem q)).choose, ((S.stable K).surjOn (P.mem q)).choose_spec.1⟩

theorem shift_atLabel (q : J) : S.shift (S.atLabel K P q).val = X q :=
  ((S.stable K).surjOn (P.mem q)).choose_spec.2

/-- Label the quotient by any set of representatives in the shifted class. -/
def labels : J ≃ S.Classes K := by
  apply Equiv.ofBijective (fun q => S.classOf K (S.atLabel K P q))
  constructor
  · intro q q' h
    apply P.separates
    rw [S.classOf_iff, S.shift_atLabel, S.shift_atLabel] at h
    exact h
  · intro c
    induction c using Quotient.inductionOn with
    | _ u =>
      obtain ⟨q, hq⟩ := P.covers _ ((S.stable K).mapsTo u.property)
      exact ⟨q, (S.classOf_iff K _ u).mpr (by rw [S.shift_atLabel]; exact hq)⟩

theorem labels_iff (q : J) (u : S.Points K) : S.labels K P q = S.classOf K u ↔
    S.shift u.val ∈ orbit (rationalPoints H) (X q) := by
  change S.classOf K (S.atLabel K P q) = _ ↔ _
  rw [S.classOf_iff, S.shift_atLabel]

end FrameLeviCover.Shift

namespace FrameLeviCover.Outer
variable {F : Type} [Field F] {G M H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom M.X.hom] [IsAffineHom H.X.hom]
  {r : H ⟶ M} {m : M ⟶ G} {B : FrameLeviCover (r ≫ m)} (D : B.Outer)
  {x : Space H} (S : B.Shift x) (K : Type) [Field K] [Algebra F K]

def includePoint (u : S.Points K) : (D.lift S).Points K := by
  refine ⟨Lie.targetMapLinear D.t F u.val, ?_⟩
  obtain ⟨g, hg⟩ := u.property
  change LieConjugateOver K (Lie.targetMapLinear D.t F S.w) (Lie.targetMapLinear D.t F u.val)
  refine ⟨g ≫ D.t.hom.hom, ?_⟩
  rw [lieKernelMapLinear_targetMapLinear, lieKernelMapLinear_targetMapLinear,
    DiagramLieCoverClass.adjoint_target, hg]

end FrameLeviCover.Outer

namespace DiagramFrame.Logarithm.Parameter.Family.Restriction
attribute [local instance] diagramTopology affineG
universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {P : DiagramFrame D} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma} {L : P.Logarithm I} {A : L.Parameter O δ}
  {V : A.Family} {i : V.Y} {R : A.residual.twist.Rebase (V.t i)}
  (U : V.Restriction i R) {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
local notation "Ω" => SeparableClosure F

namespace Refinement
variable {U} {m : R.twist.D ⟶ G} (E : U.Refinement (U.f ≫ m)) (N : E.cover.Outer)
local instance affineLarge : IsAffineHom R.twist.D.X.hom := R.red.isAffineHom
local instance smoothLarge : Smooth R.twist.D.X.hom := R.red.smooth
local notation "H₁" => rationalPoints R.twist.D
local notation "S₁" => E.lift
local notation "S₂" => N.lift E.lift

/-- The large orbit with its base vector given by the inclusion. -/
theorem large_reps : LieOrbitRepresentatives (H₁)
    {u | LieConjugateOver Ω (Lie.targetMapLinear U.f F U.x) u}
    (fun q => Lie.targetMapLinear U.f F (U.point q)) := by
  have he : A.orbitAt R = {v | LieConjugateOver Ω (Lie.targetMapLinear U.f F U.x) v} :=
    Set.ext (A.orbitAt_iff R _ U.mem)
  rw [← he]
  exact U.large

/-- The class bijection before either orbit is shifted down to the ordinary
Lie algebra. The acting groups are the two ordinary rational Levis. -/
def inclusionEquiv : (S₁).Classes Ω ≃ (S₂).Classes Ω :=
  ((S₁).labels Ω U.small).symm.trans ((S₂).labels Ω (large_reps (U := U)))

/-- Its value on every rational covering vector is induced by the actual
differential of the inclusion. -/
theorem inclusionEquiv_apply (u : (S₁).Points Ω) :
    E.inclusionEquiv N ((S₁).classOf Ω u) =
      (S₂).classOf Ω (N.includePoint (S₁) Ω u) := by
  obtain ⟨q, g, hg⟩ := U.small.covers _ (((S₁).stable Ω).mapsTo u.property)
  change g • U.point q = (S₁).shift u.val at hg
  have hq := ((S₁).labels_iff Ω U.small q u).mpr ⟨g, hg⟩
  rw [← hq, inclusionEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply ((S₂).labels_iff Ω (large_reps (U := U)) _ _).mpr
  refine ⟨rationalPoints.map U.f g, ?_⟩
  change rationalPoints.map U.f g • Lie.targetMapLinear U.f F (U.point q) =
    (S₂).shift (Lie.targetMapLinear N.t F u.val)
  rw [N.shift, ← GeometricLie.target_smul, hg]

/-- Refinement by the covering group does not change the ordinary label. -/
theorem labels_point (c : E.Index) : (S₁).labels Ω U.small c.1 =
    (S₁).classOf Ω ⟨E.point c, E.refined.2.2.mem c⟩ := by
  apply ((S₁).labels_iff Ω U.small _ _).mpr
  exact ⟨(E.transporter c.1 c.2)⁻¹, (E.shift_point c).symm⟩

end Refinement
end DiagramFrame.Logarithm.Parameter.Family.Restriction
end Langlands.Endoscopy.Weighted
