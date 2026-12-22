import Langlands.Endoscopy.Weighted.FacetModelImage
import Langlands.Endoscopy.Weighted.FacetFixedGradeProof

/-! # Tame residual models: descent, nilpotent leading terms and assembly -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- A condition relating the coordinates of a chart, a reduction of its full
fixer onto a residual group, and a reductive realization of the common grades
of that residual group. -/
structure TameCompatibility where
  holds : ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {t : Transport R k} {v : ToralPoint D ℚ} (f : C.Coordinates)
    {M : Residual t v}, f.Reduction M → M.Grading → Prop

/-- The compatibility asking for nilpotent leading terms on toral orbits of
strictly greater depth. -/
def TameCompatibility.nilpotent : TameCompatibility.{i,x,y,r,u} where
  holds f _ _ L := f.NilpotentLeading L

/-- At positions with tame root values, both full fixers reduce onto the
residual group of one cyclic grading of a reductive group over the residue
field, the reductions and the grading satisfy the given compatibilities, and
the grading is split when the first chart torus contains a maximal split
torus. -/
def TameDescentStatement (K : TameCompatibility.{i,x,y,r,u})
    (K' : TameCompatibility.{i,x,y,r,u'}) : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ}
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → E.NormalizedBy w → C.Realizes t → E.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ (f : C.Coordinates) (b : E.Coordinates),
      ∃ (M : Residual t v) (L : M.Grading) (U : f.Reduction M) (V : b.Reduction M),
        K.holds f U L ∧ K'.holds b V L ∧
        ((∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom S.toGrp.X.hom)
          (s : S.toGrp ⟶ C.G), IsMaximalSplitTorus s ∧
          ∀ z : GeometricLie.Points (SeparableClosure F) S.toGrp,
            ∃ a, z ≫ s.hom.hom = C.point a) → L.Split)

/-- At positions with tame root values, the compatibility of a reduction and
a reductive realization forces nilpotent leading terms on toral orbits of
strictly greater depth. -/
def TameNilpotentStatement (K : TameCompatibility.{i,x,y,r,u}) : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ (f : C.Coordinates) {M : Residual t v} (U : f.Reduction M) (L : M.Grading),
      K.holds f U L → f.NilpotentLeading L

/-- The nilpotence compatibility trivially yields nilpotent leading terms. -/
theorem tameNilpotent_nilpotent : TameNilpotentStatement TameCompatibility.nilpotent.{i,x,y,r,u} :=
  fun _ _ _ _ _ _ _ _ _ _ h => h

/-- The tame reduction follows from a descent with compatibilities that force
nilpotent leading terms on both charts. -/
theorem tameReduction_of_pieces (K : TameCompatibility.{i,x,y,r,u})
    (K' : TameCompatibility.{i,x,y,r,u'}) (hD : TameDescentStatement K K')
    (hN : TameNilpotentStatement K) (hN' : TameNilpotentStatement K') :
    TameReductionStatement.{i,x,y,r,u,u'} := by
  intro D W R k _ _ F _ _ _ _ A B P F' _ _ _ _ A' B' Q C E w t v N hp hr hC hE htC htE hv ht f b
  obtain ⟨M, L, U, V, hU, hV, hs⟩ := hD hp hr hC hE htC htE hv ht f b
  exact ⟨M, L, ⟨U⟩, ⟨V⟩, hN hp hr hC htC hv ht f U L hU, hN' hp hr hE htE hv ht b V L hV, hs⟩

/-- Conversely, the tame reduction is the descent for the nilpotence
compatibility. -/
theorem tameDescent_of_tameReduction (h : TameReductionStatement.{i,x,y,r,u,u'}) :
    TameDescentStatement TameCompatibility.nilpotent.{i,x,y,r,u}
      TameCompatibility.nilpotent.{i,x,y,r,u'} := by
  intro D W R k _ _ F _ _ _ _ A B P F' _ _ _ _ A' B' Q C E w t v N hp hr hC hE htC htE hv ht f b
  obtain ⟨M, L, ⟨U⟩, ⟨V⟩, hU, hV, hs⟩ := h hp hr hC hE htC htE hv ht f b
  exact ⟨M, L, U, V, hU, hV, hs⟩

/-- The common model follows from the lifting of the common grades, the
topology of full fixers, the openness of the kernels on the common grades,
the common image of the two full fixers in both directions, and a tame
descent with compatibilities forcing nilpotent leading terms on both charts. -/
theorem commonModel_of_named (K : TameCompatibility.{i,x,y,r,u})
    (K' : TameCompatibility.{i,x,y,r,u'})
    (hL : LiftGradeStatement.{i,x,y,r,u}) (hL' : LiftGradeStatement.{i,x,y,r,u'})
    (hT : FixerTopologyStatement.{i,x,y,r,u}) (hT' : FixerTopologyStatement.{i,x,y,r,u'})
    (hK : KernelOpenStatement.{i,x,y,r,u}) (hK' : KernelOpenStatement.{i,x,y,r,u'})
    (hI : CommonImageStatement.{i,x,y,r,u,u'}) (hI' : CommonImageStatement.{i,x,y,r,u',u})
    (hD : TameDescentStatement K K') (hN : TameNilpotentStatement K)
    (hN' : TameNilpotentStatement K') : CommonModelStatement.{i,x,y,r,u,u'} :=
  commonModel_of_pieces fixedGrade fixedGrade hL hL' hT hT'
    (commonReduction_of_pieces fixedGrade fixedGrade hL hL' hT hK hK' hI hI')
    (tameReduction_of_pieces K K' hD hN hN')

end Langlands.Endoscopy.Weighted.Facet
