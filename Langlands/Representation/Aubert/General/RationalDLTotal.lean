import Langlands.Representation.Aubert.General.RationalDeligneLusztig
import Langlands.Representation.Aubert.General.TerminalLinear
import Langlands.Representation.Aubert.General.RationalAubertRank
import Langlands.GroupScheme.Rational.RelativeRankProof

/-! # Shifted Deligne–Lusztig cohomology and the full Aubert functor -/

noncomputable section
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ZeroObject
open CategoryTheory CategoryTheory.Limits

namespace Langlands.Aubert.General.Complex

universe uI uG uV
variable {ι : Type uI} [LinearOrder ι] [Fintype ι]
variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
variable (P M U : Finset ι → Subgroup G)
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hclosed : ∀ s, IsClosed (U s : Set G))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s))
variable (hP : Antitone P) (hU : Monotone U)

instance cochainFunctor_additive :
    (cochainFunctor.{uI,uG,uV} P M U h hclosed hδ hP hU).Additive where
  map_add {X Y} f g := by
    apply HomologicalComplex.hom_ext
    intro q
    exact (degreeFunctor.{uI,uG,uV} P M U h hclosed hδ hP hU q).map_add (f := f) (g := g)

end Langlands.Aubert.General.Complex

universe vH
namespace Langlands.SmoothRep

/-- Glue on the whole smooth category by taking the full subcategory of all objects. -/
def glueAllBlockIsos {H : Type*} [Group H] [TopologicalSpace H]
    {J : Type*} [Fintype J] [DecidableEq J]
    {P : J → ObjectProperty (SmoothRep.{0,_,vH} ℂ H)} (hP : Renard.IsCategoryDecomposition P)
    {C : Type*} [Category* C] [Preadditive C]
    (F D : SmoothRep.{0,_,vH} ℂ H ⥤ C) [F.Additive] [D.Additive]
    (a : ∀ j, (P j).ι ⋙ F ≅ (P j).ι ⋙ D) : F ≅ D := by
  let Q : ObjectProperty (SmoothRep.{0,_,vH} ℂ H) := ⊤
  let e := glueSelectedBlockIsos hP F D Q (fun _ => True) (fun j _ => a j)
    (fun _ hn => (hn trivial).elim)
  exact Functor.isoWhiskerLeft (Q.lift (𝟭 _) (fun _ => trivial)) e

end Langlands.SmoothRep

universe u v
open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)

local notation "roots" => relativeRootSystem k G hG T i hi

variable [LinearOrder (aubertRoots hG i ν)]

instance rationalDL_additive : (rationalDL.{u,v} hG i ν hi hν).Additive := by
  unfold rationalDL
  infer_instance

instance rationalDLCohomology_additive (q : ℕ) :
    (rationalDLCohomology.{u,v} hG i ν hi hν q).Additive := by
  unfold rationalDLCohomology
  infer_instance

/-- Index cohomology by the unshifted regular Ext degree. Negative cochain
indices contribute the zero functor. -/
def rationalDLShifted (n : ℕ) : aubertReps.{u,v} hG ⥤ aubertReps.{u,v} hG :=
  if rationalCharacterRank G ≤ n then
    rationalDLCohomology hG i ν hi hν (n - rationalCharacterRank G)
  else 0

instance rationalDLShifted_additive (n : ℕ) :
    (rationalDLShifted.{u,v} hG i ν hi hν n).Additive := by
  unfold rationalDLShifted
  split <;> infer_instance

theorem rationalDLShifted_add (q : ℕ) :
    rationalDLShifted.{u,v} hG i ν hi hν (rationalCharacterRank G + q) =
      rationalDLCohomology hG i ν hi hν q := by
  simp [rationalDLShifted]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- All shifted cohomology groups up to the full split rank, on all smooth objects. -/
def rationalDLTotal : aubertReps.{u,v} hG ⥤ aubertReps.{u,v} hG where
  obj X := ⨁ fun n : Fin (splitTorusRank T + 1) => (rationalDLShifted hG i ν hi hν n.val).obj X
  map f := biproduct.map fun n : Fin (splitTorusRank T + 1) =>
    (rationalDLShifted hG i ν hi hν n.val).map f
  map_id X := by
    apply biproduct.hom_ext
    intro n
    erw [biproduct.map_π, (rationalDLShifted hG i ν hi hν n.val).map_id X,
      Category.comp_id]
  map_comp f g := by
    apply biproduct.hom_ext
    intro n
    simp only [biproduct.map_π, Functor.map_comp, Category.assoc, biproduct.map_π_assoc]

instance rationalDLTotal_additive : (rationalDLTotal.{u,v} hG i ν hi hν).Additive where
  map_add {X Y} f g := by
    unfold rationalDLTotal
    apply biproduct.hom_ext
    intro n
    simp only [biproduct.map_π, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

variable (I : Finset (aubertRoots hG i ν))

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [LinearOrder (aubertRoots hG i ν)] in
include hν in
private theorem shiftedDegree_le :
    rationalCharacterRank G + rationalAubertDegree hG i ν hi I ≤ splitTorusRank T := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  have h := (relativeRankIdentity k G hG T i hi).2.2.2.2.1
  have hs : relativeRootRank i = Fintype.card (aubertRoots hG i ν) :=
    (relativeSimpleRootBasis k G hG T i hi ν hν).2.2.trans Nat.card_eq_fintype_card
  change rationalCharacterRank G + (Fintype.card (aubertRoots hG i ν) - I.card) ≤ _
  rw [h, hs, add_comm]
  exact Nat.add_le_add_right (Nat.sub_le _ _) _

theorem rationalDLShifted_isZero (X : aubertReps.{u,v} hG)
    (hX : rationalAubertSupport hG i ν hi hν I X) (n : ℕ)
    (hn : n ≠ rationalCharacterRank G + rationalAubertDegree hG i ν hi I) :
    IsZero ((rationalDLShifted.{u,v} hG i ν hi hν n).obj X) := by
  unfold rationalDLShifted
  split
  · exact rationalDLCohomology_isZero hG i ν hi hν I X hX _ (by omega)
  · exact Functor.zero_obj X

/-- Projection to the unique potentially nonzero degree on a support. -/
def rationalDLTotalSupportIso :
    (rationalAubertSupport.{u,v} hG i ν hi hν I).ι ⋙ rationalDLTotal hG i ν hi hν ≅
      (rationalAubertSupport.{u,v} hG i ν hi hν I).ι ⋙ rationalAubertFunctor hG i ν hi hν := by
  let d : Fin (splitTorusRank T + 1) := ⟨_, Nat.lt_succ_of_le (shiftedDegree_le hG i ν hi hν I)⟩
  let A (X : aubertReps.{u,v} hG) (n : Fin (splitTorusRank T + 1)) :=
    (rationalDLShifted hG i ν hi hν n.val).obj X
  let P := rationalAubertSupport.{u,v} hG i ν hi hν I
  refine Iso.trans (Y := P.ι ⋙ rationalDLShifted hG i ν hi hν d.val) ?_ ?_
  · refine NatIso.ofComponents (fun X => {
      hom := biproduct.π (A X.obj) d
      inv := biproduct.ι (A X.obj) d
      hom_inv_id := ?_
      inv_hom_id := biproduct.ι_π_self _ _ }) ?_
    · change biproduct.π (A X.obj) d ≫ biproduct.ι (A X.obj) d = 𝟙 (⨁ A X.obj)
      apply biproduct.hom_ext
      intro n
      by_cases hn : n = d
      · subst n
        rw [Category.assoc, biproduct.ι_π_self, Category.comp_id, Category.id_comp]
      · exact (rationalDLShifted_isZero hG i ν hi hν I X.obj X.property n.val
          (fun he => hn (Fin.ext he))).eq_of_tgt _ _
    · intro X Y f
      exact biproduct.map_π (fun n : Fin (splitTorusRank T + 1) =>
        (rationalDLShifted hG i ν hi hν n.val).map f.hom) d
  · dsimp only [d]
    rw [rationalDLShifted_add]
    exact rationalDLCohomologyIsoAubert hG i ν hi hν I

/-- A single natural isomorphism on all smooth representations. -/
def rationalDLTotalIso :
    rationalDLTotal.{u,v} hG i ν hi hν ≅ rationalAubertFunctor hG i ν hi hν := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  exact SmoothRep.glueAllBlockIsos (rationalAubertDecomposition.{u,v} hG i ν hi hν)
    (rationalDLTotal.{u,v} hG i ν hi hν) (rationalAubertFunctor.{u,v} hG i ν hi hν)
    (fun j => rationalDLTotalSupportIso hG i ν hi hν j.out)

end Langlands.Aubert.General.RationalPointFamily
