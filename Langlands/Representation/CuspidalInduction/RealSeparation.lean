import Langlands.Representation.CuspidalInduction.IntegralSigns
import Langlands.Representation.CuspidalInduction.ShiftProducts
import Langlands.GroupScheme.Rational.CocharacterCentralizer
import Langlands.GroupScheme.Rational.RootFactorPairReflection

/-! The dynamic opposite cell separates an ordered triple of root groups.
The centralizer factor is recovered by uniqueness of a scheme limit. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.BruhatTits.SpecialCompact
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G} {v : TranslationSpace P.i} {m : cocharacterLattice P.S}

theorem Signs.levi (s : Signs (P := P) v m) :
    middle P.i v ≤ (Dynamic.centralizer (CommGroupScheme.groupHom m ≫ P.i)).carrier
      (Over.mk (𝟙 _)) := by
  apply sup_le
  · rw [← torusCentralizer_carrier_base]
    exact torusCentralizer_le_dynamicCentralizer P.i (CommGroupScheme.groupHom m) _
  refine iSup_le fun a => iSup_le fun ha => ?_
  exact (RelativeRoot.subgroup_le_kernelCentralizer P.i a.val _).trans
    (RelativeRoot.kernelCentralizer_le_dynamicCentralizer_of_pairing_eq_zero P.i a.val m
      ((s.zero a).mpr ha) _)

theorem unique_triple (v : TranslationSpace P.i) {a b c x y z : rationalPoints G}
    (ha : a ∈ positive P.i (-v)) (hb : b ∈ middle P.i v) (hc : c ∈ positive P.i v)
    (hx : x ∈ positive P.i (-v)) (hy : y ∈ middle P.i v) (hz : z ∈ positive P.i v)
    (e : a*b*c = x*y*z) : a = x ∧ b = y ∧ c = z := by
  obtain ⟨m,s⟩ := integral (P := P) v
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let χ := CommGroupScheme.groupHom m ≫ P.i
  let X : Over (Spec (CommRingCat.of F)) := Over.mk (𝟙 _)
  let Q := (Dynamic.unipotent (Dynamic.oppositeCocharacter χ)).carrier X
  let B := (Dynamic.parabolic χ).carrier X
  have neg : positive P.i (-v) ≤ Q := by
    dsimp only [Q,χ]
    rw [← groupHom_neg_comp_eq_oppositeCocharacter]
    exact radical_le (P := P) (v := -v) fun a => (s.neg a).1.mpr
  have pos := radical_le (P := P) (v := v) (m := m) fun a => (s a).1.mpr
  have mb : middle P.i v ≤ B := s.levi.trans (Dynamic.centralizer_le_parabolic χ X)
  have ub : positive P.i v ≤ B := pos.trans (Dynamic.unipotent_le_parabolic χ X)
  have e' : ((⟨a,neg ha⟩,⟨b*c,B.mul_mem (mb hb) (ub hc)⟩) : Q × B) =
      (⟨x,neg hx⟩,⟨y*z,B.mul_mem (mb hy) (ub hz)⟩) :=
    hasInjectiveOppositeCellMultiplication_of_isAffine P.i m X
      (show a*(b*c) = x*(y*z) by simpa only [mul_assoc] using e)
  have e₁ : a = x := congrArg (fun t : Q × B => t.1.val) e'
  have e₂ : b*c = y*z := congrArg (fun t : Q × B => t.2.val) e'
  have lim : Dynamic.HasLimit χ (b*c) b := by
    simpa only [mul_one] using (Dynamic.hasLimit_of_mem_centralizer χ (s.levi hb)).mul χ (pos hc)
  have lim' : Dynamic.HasLimit χ (b*c) y := by
    rw [e₂]
    simpa only [mul_one] using (Dynamic.hasLimit_of_mem_centralizer χ (s.levi hy)).mul χ (pos hz)
  have e₃ : b = y := lim.unique χ lim'
  rw [e₃] at e₂
  exact ⟨e₁,e₃,mul_left_cancel e₂⟩

theorem separate (v : TranslationSpace P.i)
    (q : rationalPoints G) (hq : q ∈ positive P.i (-v))
    (l : rationalPoints G) (hl : l ∈ middle P.i v)
    (u : q*l ∈ positive P.i v) : q*l = 1 :=
  (unique_triple (P := P) v hq hl (Subgroup.one_mem _) (Subgroup.one_mem _)
    (Subgroup.one_mem _) u (by simp)).2.2.symm

theorem ordered {K : Subgroup (rationalPoints G)} (v : TranslationSpace P.i)
    (onto : OrderedOnto K (positive P.i (-v) ⊓ K) (middle P.i v ⊓ K)
      (positive P.i v ⊓ K)) :
    HasIwahoriIntersectionDecomposition K (middle P.i v)
      (positive P.i (-v)) (positive P.i v) := by
  constructor
  · intro a b e
    have eq : middle P.i (-v) = middle P.i v := by rw [middle,middle,zero_neg]
    obtain ⟨h,k,l⟩ := unique_triple (P := P) (-v)
      (by rw [neg_neg]; exact a.1.property.2) (by rw [eq]; exact a.2.1.property.2) a.2.2.property.2
      (by rw [neg_neg]; exact b.1.property.2) (by rw [eq]; exact b.2.1.property.2) b.2.2.property.2
      (congrArg Subtype.val e)
    exact Prod.ext (Subtype.ext h) (Prod.ext (Subtype.ext k) (Subtype.ext l))
  intro g
  obtain ⟨u,hu,l,hl,q,hq,e⟩ := onto.reverse _ g.property
  exact ⟨(⟨u,hu.2,hu.1⟩,⟨l,hl.2,hl.1⟩,⟨q,hq.2,hq.1⟩),Subtype.ext e⟩

end CuspidalInduction.RootMotion
