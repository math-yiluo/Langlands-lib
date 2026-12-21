import Langlands.Geometry.Dualizing.FiniteTrace
import WeilConjectures.TraceFormula.PointTrace

/-! # Ordinary sections of dualizing complexes -/

noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Pretriangulated
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

namespace Langlands.Geometry.Dualizing

universe u

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- Complementary open and closed immersions of finite type schemes. -/
structure Decomposition (K : Type u) [Field K] where
  X : Over (Spec (.of K))
  U : Over (Spec (.of K))
  Z : Over (Spec (.of K))
  [xLft : LocallyOfFiniteType X.hom]
  [xQc : QuasiCompact X.hom]
  [uLft : LocallyOfFiniteType U.hom]
  [uQc : QuasiCompact U.hom]
  [zLft : LocallyOfFiniteType Z.hom]
  [zQc : QuasiCompact Z.hom]
  j : U ⟶ X
  i : Z ⟶ X
  [isOpen : IsOpenImmersion j.left]
  [isClosed : IsClosedImmersion i.left]
  complement : Set.range i.left = (Set.range j.left)ᶜ

attribute [instance] Decomposition.xLft Decomposition.xQc Decomposition.uLft Decomposition.uQc
  Decomposition.zLft Decomposition.zQc Decomposition.isOpen Decomposition.isClosed

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K]

namespace Family

variable (D : Family ℓ K)

/-- Ordinary derived sections of the dualizing complex. -/
def sections (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :
    DerivedCategory (PointMod ℓ K) :=
  (direct ℓ X.hom).obj (D.omega X).obj

variable {X Y : Over (Spec (.of K))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]

/-- Ordinary sections of the finite trace. -/
def traceMap (f : Y ⟶ X) [IsFinite f.left] : D.sections Y ⟶ D.sections X :=
  (directComp ℓ f.left X.hom (Over.w f)).inv.app (D.omega Y).obj ≫
    (direct ℓ X.hom).map (D.tr f)

/-- Ordinary sections of the open restriction. -/
def restrictMap (j : Y ⟶ X) [IsOpenImmersion j.left] : D.sections X ⟶ D.sections Y :=
  (direct ℓ X.hom).map (D.res j) ≫ (directComp ℓ j.left X.hom (Over.w j)).hom.app (D.omega Y).obj

/-- Composition of finite traces after applying ordinary sections. -/
def Composes : Prop :=
  ∀ {X Y Z : Over (Spec (.of K))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (g : Z ⟶ Y) (f : Y ⟶ X) [IsFinite g.left] [IsFinite f.left],
    letI : IsFinite (g ≫ f).left := inferInstanceAs (IsFinite (g.left ≫ f.left))
    D.traceMap (g ≫ f) = D.traceMap g ≫ D.traceMap f

/-- Natural localization triangles with the given finite trace and open restriction. -/
def Localizes : Prop :=
  ∃ δ : ∀ A : Decomposition K, D.sections A.U ⟶ (D.sections A.Z) ⟦(1 : ℤ)⟧,
    (∀ A, Triangle.mk (D.traceMap A.i) (D.restrictMap A.j) (δ A) ∈ distTriang _) ∧
    ∀ (B A : Decomposition K) (s : B.U ⟶ A.U) (r : B.X ⟶ A.X) (t : B.Z ⟶ A.Z)
      [IsFinite s.left] [IsFinite r.left] [IsFinite t.left],
      s ≫ A.j = B.j ≫ r → t ≫ A.i = B.i ≫ r →
      D.traceMap t ≫ D.traceMap A.i = D.traceMap B.i ≫ D.traceMap r ∧
      D.traceMap r ≫ D.restrictMap A.j = D.restrictMap B.j ≫ D.traceMap s ∧
      D.traceMap s ≫ δ A = δ B ≫ (D.traceMap t) ⟦(1 : ℤ)⟧'

/-- The derived sections belong to the bounded constructible subcategory on the point. -/
def Bounded : Prop :=
  ∀ (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom],
    ProEtale.boundedConstructible (coeff ℓ (point K).left) (D.sections X)

end Family

/-- Ordinary sections of a dualizing family have bounded constructible, functorial
localization for finite maps of decompositions. -/
def SectionsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (D : Family ℓ K),
    D.Transitive → D.ClosedAdjunction → D.Restricts → D.OpenBaseChange →
    D.Composes ∧ D.Localizes ∧ D.Bounded

end Langlands.Geometry.Dualizing
