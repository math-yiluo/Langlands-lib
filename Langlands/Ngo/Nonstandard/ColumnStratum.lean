import Langlands.Ngo.Nonstandard.SimpleColumns
import Langlands.Geometry.Perverse.ImmersionSupportProof
import Langlands.Geometry.Perverse.GenericLissityProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor

/-! # One lisse stratum for the local simple constituents -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ProEtale
open scoped CategoryTheory.Obj ENat ZeroObject

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 30000] adicDerived restrictionAdditive

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y U : Scheme.{u}}

variable {V : Scheme.{u}}

/-- Perverse up to isomorphism, without subobjects or quotients on the boundary. -/
def IsBoundaryFreePerverse (J : Heart ℓ Y ⥤ Heart ℓ U) (D : Db ℓ Y) : Prop :=
  ∃ L : Heart ℓ Y, NoBoundary J L ∧ Nonempty (L.obj ≅ D)

section
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor
/-- Ordinary cohomology of a composite pullback, with the pullbacks taken in stages. -/
def columnPullPair (a : U ⟶ V) (i : V ⟶ X) (C : Db ℓ X) (q : ℤ) :
    (ordinary ℓ U q).obj ((pull ℓ (a ≫ i)).obj C) ≅
      (ordinary ℓ U q).obj ((pull ℓ a).obj ((pull ℓ i).obj C)) :=
  (pullOrdinaryIso ℓ (a ≫ i) C q).symm ≪≫
    (CondensedRing.upperStarComp (Profinite.padicAlgClRingObj ℓ) a i).app ((ordinary ℓ X q).obj C) ≪≫
    ((a)^*⟦Profinite.padicAlgClRingObj ℓ⟧).mapIso (pullOrdinaryIso ℓ i C q) ≪≫
    pullOrdinaryIso ℓ a _ q
end

/-- Generic lissity on a reduced model of the support. -/
theorem exists_columnStratum {F : Type u} [Field F] [PerfectField F]
    [AlgebraicGeometry.IsReduced V] [Nonempty V] (b : V ⟶ Spec (.of F))
    [LocallyOfFiniteType b] [QuasiCompact b] (i : V ⟶ X) (C : Db ℓ X) :
    ∃ (W : V.Opens) (d : ℕ), IsAffineOpen W ∧ IrreducibleSpace W ∧
      SmoothOfRelativeDimension d (W.ι ≫ b) ∧ LisseCohomology ℓ ((pull ℓ (W.ι ≫ i)).obj C) := by
  obtain ⟨W, d, ha, hi, hs, hl⟩ := genericLissity F ℓ V b ((pull ℓ i).obj C)
  exact ⟨W, d, ha, hi, hs, fun q => (hl q).of_iso (columnPullPair W.ι i C q).symm⟩

/-- The test open need only map to the stratum over the ambient scheme. -/
theorem columnLisse_square {j : U ⟶ Y} {g : Y ⟶ X} {a : U ⟶ V} {i : V ⟶ X}
    (sq : j ≫ g = a ≫ i) {C : Db ℓ X} (hl : LisseCohomology ℓ ((pull ℓ i).obj C)) :
    LisseCohomology ℓ ((pull ℓ j).obj ((pull ℓ g).obj C)) := by
  intro q
  have h := IsLocallyFree.upperStar (Profinite.padicAlgClRingObj ℓ) a (hl q)
  refine h.of_iso (pullOrdinaryIso ℓ a _ q ≪≫ (columnPullPair a i C q).symm ≪≫ ?_ ≪≫
    columnPullPair j g C q)
  rw [sq]

theorem columnLisse_retract {C D : Db ℓ X} (r : Retract D C) (hl : LisseCohomology ℓ C) :
    LisseCohomology ℓ D := by
  intro q
  let E := adicSheafEquivCondensedMod ℓ X
  let t := r.map (ordinary ℓ X q ⋙ E.inverse)
  have h := IsAdicLisseSheaf.of_retract t (isAdicLisseSheaf_inverse_obj_of_isLocallyFree (hl q))
  exact IsLocallyFree.of_iso (E.counitIso.app _) h.isLocallyFree

private theorem lisseTransport {C D : Db ℓ X} (e : C ≅ D) (hl : LisseCohomology ℓ C) :
    LisseCohomology ℓ D :=
  fun q => (hl q).of_iso ((ordinary ℓ X q).mapIso e)

theorem columnLisse_shift [TopologicalSpace.NoetherianSpace X] {C : Db ℓ X}
    (m : ℤ) (hl : LisseCohomology ℓ C) : LisseCohomology ℓ (C⟦m⟧) := by
  intro q
  exact (hl (m + q)).of_iso (((DerivedCategory.homologyFunctor (Modules ℓ X) q).mapIso
    (((ProEtale.boundedConstructible (coeff ℓ X)).ι.commShiftIso m).app C) ≪≫
    ((DerivedCategory.homologyFunctor (Modules ℓ X) 0).shiftIso m q (m + q) rfl).app C.obj).symm)

/-- Transfer lissity of the total complex to a shifted retract after restriction. -/
theorem columnLisse_summand [TopologicalSpace.NoetherianSpace U]
    (G : Db ℓ X ⥤ Db ℓ U) [G.CommShift ℤ] {C D : Db ℓ X} {m : ℤ}
    (r : Retract (D⟦m⟧) C) (hl : LisseCohomology ℓ (G.obj C)) : LisseCohomology ℓ (G.obj D) := by
  have h := lisseTransport ((G.commShiftIso m).app D) (columnLisse_retract (r.map G) hl)
  exact lisseTransport ((shiftEquiv (Db ℓ U) m).unitIso.symm.app _) (columnLisse_shift (-m) h)

variable [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
    [TopologicalSpace.NoetherianSpace U] [HasFiniteBiproducts (Heart ℓ Y)]
    {C A : Db ℓ X} {h : HasMiddleCut ℓ X 0} {Z : Set X} {B : ℤ → Heart ℓ X}
    {s : ∀ i, Retract (B i) ((perverseCohomology ℓ X h i).obj C)}
    {a : ∀ i, ((perverseCohomology ℓ X h i).obj C).obj⟦-i⟧ ⟶ C}
    {b : ∀ i, C ⟶ ((perverseCohomology ℓ X h i).obj C).obj⟦-i⟧}
    {g : Y ⟶ X} {n k : ℤ} {t : Y} {F : Type u} [Field F] {d : ℕ}
    [IsLocallyNoetherian U] [CompactSpace U] [IrreducibleSpace U] [IsRegular U]

/-- A single lisse stratum for the total complex suffices for every simple test. -/
theorem HasLocalColumns.of_stratum (len : LengthInduction (Heart ℓ X))
    (degrees : SplitPerverseDegrees ℓ h A) (c : Retract C A)
    (sum : PerverseSum ℓ C (fun i => (perverseCohomology ℓ X h i).obj C) a b)
    (hs : IsSupportSummand h C Z B s)
    (base : U ⟶ Spec (.of F)) (hd : topologicalKrullDim U = (d : ℕ∞))
    {j : U ⟶ Y} [IsOpenImmersion j] {hj : PreservesHeart ℓ j}
    {I : Heart ℓ U ⥤ Heart ℓ Y} (ext : IsIntermediateExtension (restrictHeart ℓ j hj) I)
    {w : U} (hw : IsGenericPoint w Set.univ) (ht : j w = t)
    (deg : -k + n = -(d : ℤ))
    {i : V ⟶ X} {f : U ⟶ V} (sq : j ≫ g = f ≫ i)
    (hl : LisseCohomology ℓ ((pull ℓ i).obj C))
    (test : ∀ (T : Heart ℓ X) [Simple T], closedSupport ℓ T.obj = Z →
      (∃ i, Nonempty (Retract T ((perverseCohomology ℓ X h i).obj C))) →
      IsBoundaryFreePerverse (restrictHeart ℓ j hj) (((pull ℓ g).obj T.obj) ⟦-n⟧)) :
    HasLocalColumns B k g t := by
  refine HasLocalColumns.of_simples len degrees c sum hs base hd ext hw ht deg ?_
  intro T _ hZ hr
  obtain ⟨L, hL, ⟨e⟩⟩ := test T hZ hr
  refine ⟨L, hL, ?_, ⟨e⟩⟩
  obtain ⟨m, ⟨r⟩⟩ := hr
  let t' : Retract (T.obj⟦-m⟧) C :=
    (r.map ((heart ℓ X).ι ⋙ shiftFunctor (Db ℓ X) (-m))).trans ⟨a m, b m, sum.1 m⟩
  have ht' := columnLisse_summand (pull ℓ g ⋙ pull ℓ j) t' (columnLisse_square sq hl)
  exact lisseTransport ((((pull ℓ j).commShiftIso (-n)).app ((pull ℓ g).obj T.obj)).symm ≪≫
    (pull ℓ j).mapIso e.symm) (columnLisse_shift (-n) ht')

end Langlands.Ngo.Nonstandard
