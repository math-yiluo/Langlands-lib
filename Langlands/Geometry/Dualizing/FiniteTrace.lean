import Langlands.Geometry.Perverse.ImmersionSupport
import WeilConjectures.TraceFormula.Dualizing
import WeilConjectures.TraceFormula.CompactPullback
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LowerStarComp

/-! # Dualizing complexes on finite type schemes and trace along finite maps -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor
open Langlands.Geometry.Perverse

namespace Langlands.Geometry.Dualizing

universe u

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]

/-- Ambient derived direct image with condensed algebraic ℓ-adic coefficients. -/
abbrev direct {Y X : Scheme.{u}} (f : Y ⟶ X) :=
  R((f)_*⟦Profinite.padicAlgClRingObj ℓ⟧)

/-- Composition of ambient direct images, allowing a specified composite. -/
def directComp {Z Y X : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)
    {h : Z ⟶ X} (w : g ≫ f = h) : direct ℓ g ⋙ direct ℓ f ≅ direct ℓ h :=
  rightDerivedLowerStarComp (Profinite.padicAlgClRingObj ℓ) g f ≪≫
    eqToIso (congrArg (direct ℓ) w)

/-- The proper trace on the separated dualizing complexes. -/
def separatedTrace [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {Y X : Over (Spec (.of K))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (f : Y ⟶ X) [IsProper f.left] :
    (direct ℓ f.left).obj (dualizingComplex' ℓ Y).obj ⟶ (dualizingComplex' ℓ X).obj :=
  ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ f).inv.app _ ≫
    ((boundedConstructibleUpperShriekAdjunction ℓ f).homEquiv _ _).symm
      (dualizingComplexComp ℓ f).inv).hom

/-- Complexes on all finite type schemes, with finite traces and open restrictions. -/
structure Family (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] where
  omega : ∀ (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom],
    Db ℓ X.left
  tr : ∀ {Y X : Over (Spec (.of K))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (f : Y ⟶ X) [IsFinite f.left], (direct ℓ f.left).obj (omega Y).obj ⟶ (omega X).obj
  res : ∀ {U X : Over (Spec (.of K))}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (j : U ⟶ X) [IsOpenImmersion j.left], (omega X).obj ⟶ (direct ℓ j.left).obj (omega U).obj

namespace Family

variable {ℓ} (D : Family ℓ K)

/-- The separated comparisons simultaneously identify all finite traces. -/
def Normalized [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] : Prop :=
  ∃ e : ∀ (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom], D.omega X ≅ dualizingComplex' ℓ X,
    ∀ {Y X : Over (Spec (.of K))}
      [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
      [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
      (f : Y ⟶ X) [IsFinite f.left],
      D.tr f ≫ (e X).hom.hom = (direct ℓ f.left).map (e Y).hom.hom ≫ separatedTrace ℓ f

/-- Compatibility with composition of finite maps and topological invariance. -/
def Transitive : Prop :=
  ∀ {Y X : Over (Spec (.of K))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (f : Y ⟶ X) [IsFinite f.left],
    (IsUniversalHomeomorphism f.left → IsIso (D.tr f)) ∧
    ∀ {Z : Over (Spec (.of K))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
      (g : Z ⟶ Y) [IsFinite g.left],
      letI : IsFinite (g ≫ f).left := inferInstanceAs (IsFinite (g.left ≫ f.left))
      (direct ℓ f.left).map (D.tr g) ≫ D.tr f =
        (directComp ℓ g.left f.left rfl).hom.app (D.omega Z).obj ≫ D.tr (g ≫ f)

/-- Closed trace represents maps into the dualizing complex on objects supported
on the closed subscheme. -/
def ClosedAdjunction : Prop :=
  ∀ {Z X : Over (Spec (.of K))}
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] (A : Db ℓ Z.left),
    Function.Bijective (fun f : A.obj ⟶ (D.omega Z).obj ↦ (direct ℓ i.left).map f ≫ D.tr i)

/-- The adjoints of open restrictions are isomorphisms. -/
def Restricts : Prop :=
  ∀ {U X : Over (Spec (.of K))}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (j : U ⟶ X) [IsOpenImmersion j.left],
    IsIso (((derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) j.left).homEquiv
      _ _).symm (D.res j))

/-- Finite trace commutes with restriction to an open subscheme. -/
def OpenBaseChange : Prop :=
  ∀ {V U Y X : Over (Spec (.of K))}
    [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (p : V ⟶ Y) (j : U ⟶ X) [IsOpenImmersion p.left] [IsOpenImmersion j.left]
    (f : Y ⟶ X) (s : V ⟶ U) [IsFinite f.left] [IsFinite s.left]
    (h : IsPullback p.left s.left f.left j.left),
    D.tr f ≫ D.res j = (direct ℓ f.left).map (D.res p) ≫
      (directComp ℓ p.left f.left h.w).hom.app (D.omega V).obj ≫
      (directComp ℓ s.left j.left rfl).inv.app (D.omega V).obj ≫ (direct ℓ j.left).map (D.tr s)

end Family

/-- Geometric dualizing complexes with finite traces, normalized on separated schemes. -/
def FiniteTraceStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)],
    ∃ D : Family ℓ K, D.Normalized ∧ D.Transitive ∧ D.ClosedAdjunction ∧ D.Restricts ∧
      D.OpenBaseChange

end Langlands.Geometry.Dualizing
