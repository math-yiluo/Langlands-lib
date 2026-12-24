import Langlands.Endoscopy.Weighted.FacetGeometricPieces

/-! # The split model from the word model and subsystem subgroups -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u

/-- The word model: a chart normalized by words `w : Words W` gives a split
chart over the residue field with root set `W`, whose root vectors are the
word vectors of `w` and which is rational over the residue field. -/
def SplitWordModelStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W},
    C.NormalizedBy w → ∃ M : SplitChart W k, M.FromWords w ∧ M.Rational

/-- Subsystem subgroups in good residue characteristic: when a chart with root
set `R` is normalized by words for `W`, every rational split chart over the
residue field with root set `W` restricts to a rational split chart with root
set `R` along a closed subgroup. -/
def SplitSubsystemStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → ∀ M : SplitChart W k, M.Rational →
    ∃ (S : SplitChart R k) (h : R ⊆ W) (j : S.G ⟶ M.G), M.Restricts S h j ∧ S.Rational

/-- The geometric split rank of the group of a split chart is at most the rank
of the character lattice. -/
def SplitChartRankStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] (S : SplitChart R k),
    splitRank (Functor.obj (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k)))
      S.G) ≤ (Module.finrank ℤ D.X : ℕ∞)

/-- The split model in good residue characteristic: `SplitModelStatement`
under the hypotheses `WaldspurgerGood N p` and `rank D.X ≤ N` of the grading
statements. -/
def SplitModelGoodStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w →
    ∃ S : SplitChart R k, S.NormalizedBy w ∧ S.Rational ∧
      splitRank (Functor.obj (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k)))
        S.G) ≤ (Module.finrank ℤ D.X : ℕ∞)

/-- The split model implies its good-characteristic form. -/
theorem splitModelGood_of_splitModel (h : SplitModelStatement.{i,x,y,r,u}) :
    SplitModelGoodStatement.{i,x,y,r,u} :=
  fun _ _ hC => h hC

/-- The word model, the subsystem subgroups and the rank bound give the split
model in good residue characteristic: the restriction of the word model is
normalized by the words. -/
theorem splitModelGood_of_pieces (hW : SplitWordModelStatement.{i,x,y,r,u})
    (hS : SplitSubsystemStatement.{i,x,y,r,u}) (hR : SplitChartRankStatement.{i,x,y,r}) :
    SplitModelGoodStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w N hp hr hC
  obtain ⟨M, hM, hMr⟩ := hW hC
  obtain ⟨S, h, j, hj, hSr⟩ := hS hp hr hC M hMr
  exact ⟨S, ⟨M, h, j, hM, hj⟩, hSr, hR S⟩

/-- A standard geometric cyclic grading follows from the split model in good
residue characteristic, the integral comparison, the tame generation of the
transport data, the rigidity of split coordinates and the eigenspace
description of the grades. -/
def GeometricAssemblyGoodStatement : Prop :=
  SplitModelGoodStatement.{i,x,y,r,u} → SplitRealizationStatement.{i,x,y,r,u} →
    TransportGenerationStatement.{i,x,y,r,u} → SplitRigidityStatement.{i,x,y,r} →
    RootsGradeStatement.{r} → StandardGeometricGradingStatement.{i,x,y,r,u}

/-- The good-characteristic assembly implies the assembly from the split
model. -/
theorem geometricAssembly_of_good (h : GeometricAssemblyGoodStatement.{i,x,y,r,u}) :
    GeometricAssemblyStatement.{i,x,y,r,u} :=
  fun hM => h (splitModelGood_of_splitModel hM)

end Langlands.Endoscopy.Weighted.Facet
