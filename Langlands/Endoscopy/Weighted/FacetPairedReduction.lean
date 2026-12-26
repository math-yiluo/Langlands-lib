import Langlands.Endoscopy.Weighted.FacetLeviSlice
import Langlands.Endoscopy.Weighted.FacetTameModel
import Langlands.Endoscopy.Weighted.FacetImageMatch
import Langlands.Endoscopy.Weighted.FacetKernelOpenProof
import Langlands.Endoscopy.Weighted.FacetFixerOpenCompact

/-! # Paired reductions for the intermediate Levi at arbitrary positions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj RationalLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

section Reduction

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {f : C.Coordinates} {t : Transport R k} {v : ToralPoint D ℚ}
  {M : Residual t v}

/-- Regard a full compact reduction as a reduction on the actual fixer. -/
def Compact.Full.reduction {U : Compact f M} (h : U.Full) : f.Reduction M := by
  have hK : U.K = C.fixer v := Subgroup.ext h
  obtain ⟨K, _, _, red, onto, kerOpen, range_eq, stable, equivariant⟩ := U
  change K = C.fixer v at hK
  subst K
  refine ⟨red, onto, kerOpen, ?_⟩
  intro d g X Y hY
  have e : Y = ⟨g.val • X.val, stable d g X⟩ := Subtype.ext hY
  subst Y
  exact fun _ _ => equivariant d g X

end Reduction

/-- Forget the grading and support conditions of a common model. -/
theorem CommonModelStatement.reductions (hM : CommonModelStatement.{i,x,y,r,u,u'}) :
    CommonReductionStatement.{i,x,y,r,u,u'} := by
  intro D W R k _ _ F _ _ _ _ A B P F' _ _ _ _ A' B' Q C E w t v N hp hr hC hE htC htE hv f b
  obtain ⟨M⟩ := hM hp hr hC hE htC htE hv f b
  exact ⟨M.M, ⟨M.full.reduction⟩, ⟨M.full'.reduction⟩⟩

/-- At tame root values, equal residual reductions give matching actions.
At the remaining positions use matching in each direction separately. -/
theorem commonReduction_of_tameModel_nonTameImage
    (hM : TameCommonModelStatement.{i,x,y,r,u,u'})
    (hX : NonTameImageStatement.{i,x,y,r,u,u'})
    (hX' : NonTameImageStatement.{i,x,y,r,u',u}) :
    CommonReductionStatement.{i,x,y,r,u,u'} := by
  refine commonReduction_of_pieces fixedGrade fixedGrade liftGradeStatement liftGradeStatement
    fullFixerTopology kernelOpen kernelOpen ?_ ?_
  · intro D W R k _ _ F _ _ _ _ A B P F' _ _ _ _ A' B' Q C E w t v N hp hr hC hE htC htE hv f b g hg
    by_cases ht : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den
    · obtain ⟨M⟩ := hM hp hr hC hE htC htE hv ht f b
      exact Chart.Coordinates.exists_matches_of_reductions htC htE hv
        M.full.reduction M.full'.reduction hg
    · push Not at ht
      exact hX hp hr hC hE htC htE hv ht f b g hg
  · intro D W R k _ _ F' _ _ _ _ A' B' Q F _ _ _ _ A B P E C w t v N hp hr hE hC htE htC hv b f g hg
    by_cases ht : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den
    · obtain ⟨M⟩ := hM hp hr hC hE htC htE hv ht f b
      exact Chart.Coordinates.exists_matches_of_reductions htE htC hv
        M.full'.reduction M.full.reduction hg
    · push Not at ht
      exact hX' hp hr hE hC htE htC hv ht b f g hg

namespace Inherited.Parabolic.Slice

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {s : Transport T k} {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {J : Y.Parabolic T q}
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {P' : TameGrading B'} {Y' : Inherited t S W v₀ e P'} {J' : Y'.Parabolic T q}

/-- Common full reductions suffice to form the two Levi compacts at `v`. -/
theorem exists_paired_at_of_reductions (L : J.Slice s v d) (L' : J'.Slice s v d)
    (hR : CommonReductionStatement.{i,x,y,r,u,u'})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hv : t.Position v) :
    ∃ Z : Residual s v, Nonempty (L.inherited.At Z) ∧ Nonempty (L'.inherited.At Z) := by
  have hs := L.restriction.position hv
  obtain ⟨Z, ⟨U⟩, ⟨U'⟩⟩ := hR hp hr L.inherited.words L'.inherited.words L.realizes L'.realizes
    hs L.b L'.b
  obtain ⟨ho, hc⟩ := fullFixerTopology hp hr L.inherited.words L.realizes hs
  obtain ⟨ho', hc'⟩ := fullFixerTopology hp hr L'.inherited.words L'.realizes hs
  have rL : ∀ a, (L.b.leading v a).range = s.grade v a :=
    fun a => le_antisymm (fixedGrade L.realizes L.b v a hs) (liftGradeStatement L.realizes L.b v a hs)
  have rL' : ∀ a, (L'.b.leading v a).range = s.grade v a :=
    fun a => le_antisymm (fixedGrade L'.realizes L'.b v a hs)
      (liftGradeStatement L'.realizes L'.b v a hs)
  exact ⟨Z, ⟨⟨U.toCompact ho hc rL, U.toCompact_full ho hc rL⟩⟩,
    ⟨⟨U'.toCompact ho' hc' rL', U'.toCompact_full ho' hc' rL'⟩⟩⟩

end Inherited.Parabolic.Slice
end Langlands.Endoscopy.Weighted.Facet
