import Langlands.Endoscopy.Weighted.FacetAdapted
import Langlands.Endoscopy.Weighted.FacetOrbitDepth

/-! # Common full fixer reductions and their finite-field grading -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {C : Chart R P} {E : Chart R Q} {t : Transport R k} {v : ToralPoint D ℚ}

/-- Full compact reductions in the two charts. At positions with tame root
    values the grading controls both orbit supports. A maximal split torus
    in the first chart suffices for the weight comparison. -/
structure CommonModel (f : C.Coordinates) (b : E.Coordinates) (t : Transport R k)
    (v : ToralPoint D ℚ) where
  M : Residual t v
  left : Compact f M
  right : Compact b M
  full : left.Full
  full' : right.Full
  graded : (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∃ L : M.Grading, left.NilpotentSupport L ∧ right.NilpotentSupport L ∧
      ((∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom S.toGrp.X.hom)
        (s : S.toGrp ⟶ C.G), IsMaximalSplitTorus s ∧
        ∀ z : GeometricLie.Points (SeparableClosure F) S.toGrp,
          ∃ a, z ≫ s.hom.hom = C.point a) → L.Split)

/-- Common full fixer reductions for realizations of the same descent
    in corresponding normalizations. -/
def CommonModelStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ}
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → E.NormalizedBy w → C.Realizes t → E.Realizes t → t.Position v →
    ∀ (f : C.Coordinates) (b : E.Coordinates), Nonempty (CommonModel f b t v)

/-- The finite-field raising property gives the same orbit condition on
    either side, using only membership in the appropriate lattice. -/
theorem Compact.NilpotentSupport.raises {f : C.Coordinates} {M : Residual t v}
    {U : Compact f M} {L : M.Grading} (hs : U.NilpotentSupport L) (hL : L.Split)
    (hRaise : GradedNilpotentRaisingStatement.{r}) {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    {d : ℚ} {X : ToralPoint D B.tameField} {y : f.lattice v d}
    (hlt : ∀ χ, (d : WithTop ℚ) < P.graded.val (X χ)) (hy : C.OnOrbit X y.val) :
    M.Raises d (f.reduce v d t (U.range_eq d).le y) :=
  hL.raises hRaise hp hr (hs d X hlt y hy)

end Langlands.Endoscopy.Weighted.Facet
