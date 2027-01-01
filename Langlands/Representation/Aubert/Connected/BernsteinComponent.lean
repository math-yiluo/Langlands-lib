import Langlands.Representation.Aubert.Connected.BernsteinDegree
import Langlands.Representation.Aubert.General.RationalOppositeJacquetRank
import Langlands.Representation.CuspidalSupport.BernsteinBlock

/-! # The support size and degree of an actual inertial class -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme CuspidalSupport SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}

private theorem rank_iso (e : G ≅ H) : rationalCharacterRank G = rationalCharacterRank H := by
  let E : rationalCharacters G ≃+ rationalCharacters H :=
    { (characterRestrict e.inv) with
      invFun := characterRestrict e.hom
      left_inv := by
        intro χ
        change (characterRestrict e.hom).comp (characterRestrict e.inv) χ = χ
        rw [← characterRestrict_comp, e.hom_inv_id, characterRestrict_id]
        rfl
      right_inv := by
        intro χ
        change (characterRestrict e.inv).comp (characterRestrict e.hom) χ = χ
        rw [← characterRestrict_comp, e.inv_hom_id, characterRestrict_id]
        rfl }
  exact (E.toIntLinearEquiv.baseChange ℤ ℚ _ _).finrank_eq

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

local instance componentAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance componentTopology : TopologicalSpace (rationalPoints G) := pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  (family : BernsteinStandardFamily i ν)

private theorem card_congr (a b : BernsteinCuspidalDatum.{u,v} i ν family)
    (hab : IsBernsteinInertiaRelated i ν family a b) : a.roots.card = b.roots.card := by
  obtain ⟨c, _⟩ := hab
  let hG := family.connectedReductive
  let hi := family.maximalSplitTorus
  let hν := family.genericCocharacter
  have eq := (rationalBernsteinDegree_eq_levi hG i ν hi hν a.roots).trans
    ((rank_iso c.iso).trans (rationalBernsteinDegree_eq_levi hG i ν hi hν b.roots).symm)
  have := hi.isSplitSubtorus.mono
  let := simpleRelativeRootFintype i (relativeRootSystem k G hG T i hi) hi.isSplitSubtorus.1 ν
  have ht := (relativeRankIdentity k G hG T i hi).2.2.2.2.1
  rw [(relativeSimpleRootBasis k G hG T i hi ν hν).2.2, Nat.card_eq_fintype_card] at ht
  change splitTorusRank T = Fintype.card (SimpleRoot i ν) + rationalCharacterRank G at ht
  unfold rationalBernsteinDegree at eq
  have ha := Finset.card_le_univ a.roots
  have hb := Finset.card_le_univ b.roots
  omega

/-- The number of retained simple roots of the cuspidal Levi, independent of
representative in the inertial quotient. -/
def rationalBernsteinComponentSize (s : BernsteinInertialClass.{u,v} i ν family) : ℕ :=
  Quotient.lift (fun a : BernsteinCuspidalDatum.{u,v} i ν family => a.roots.card)
    (card_congr i ν family) s

/-- The degree at an inertial class counts rational characters of the Levi
of any representative. -/
theorem rationalBernsteinComponentDegree (a : BernsteinCuspidalDatum.{u,v} i ν family) :
    rationalBernsteinDegree T
      (rationalBernsteinComponentSize i ν family (bernsteinInertialClass i ν family a)) =
      rationalCharacterRank (bernsteinLeviScheme i ν a.roots) :=
  rationalBernsteinDegree_eq_levi family.connectedReductive i ν family.maximalSplitTorus
    family.genericCocharacter a.roots

/-- Every irreducible subquotient of an object of the block has the required
support size, without a finite-length assumption. -/
theorem rationalAubertRank_of_bernsteinBlock
    (s : BernsteinInertialClass.{u,max (u+1) v} i ν family)
    (X : aubertReps.{u,v} family.connectedReductive)
    (hX : bernsteinBlockProperty.{u,max (u+1) v} i ν family s X) :
    rationalAubertRank.{u,v} family.connectedReductive i ν family.maximalSplitTorus
      family.genericCocharacter (rationalBernsteinComponentSize i ν family s) X := by
  intro π hπ hsub
  obtain ⟨a, rfl, _, ha⟩ := (bernsteinBlockProperty_iff_saturated.{u,max (u+1) v} s X).mp hX π hπ hsub
  let M := Standard.leviScheme i ν (rootSet i ν a.roots)
  have : IsAffineHom M.X.hom := (aubertLeviScheme_isConnectedReductive family.connectedReductive
    i ν family.maximalSplitTorus family.genericCocharacter a.roots).isAffineHom
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  let : TopologicalSpace (rationalPoints M) := pointTopology
  exact ⟨a.roots, rfl, hπ, bernsteinLiteralLeviRep i ν a.roots a.representation,
    isIrreducible_pullback (leviRationalPointHomeomorph i ν a.roots).symm a.irreducible,
    a.cuspidal, ha⟩

end Langlands.Aubert.General.RationalPointFamily
