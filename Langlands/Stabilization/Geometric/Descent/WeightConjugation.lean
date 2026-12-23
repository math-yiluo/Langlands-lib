import Langlands.Stabilization.Geometric.Descent.Weights
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.RegularMatrixProductSemisimple
import Langlands.GroupScheme.CorepresentedComultiplication

/-! # Rational conjugation and the descent indicator -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison Global Global.AdelicGroupPoints

section Field

variable {F : Type u} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H) (x : rationalPoints G) (e : G ≅ H)

/-- Transport on the connected centralizer induced by an ambient isomorphism. -/
def neutralIsoOfIso : identityComponent (fullCentralizer hG x).group ≅
    identityComponent (fullCentralizer hH (rationalPoints.map e.hom x)).group :=
  (isRepresentedBy_pointCentralizer_comp_iso (fullCentralizer hG x).represents e).identityComponentIso
    (fullCentralizer hH (rationalPoints.map e.hom x)).represents

theorem neutralIsoOfIso_fac :
    (neutralIsoOfIso hG hH x e).hom ≫ neutralι hH (rationalPoints.map e.hom x) =
      neutralι hG x ≫ e.hom := by
  unfold neutralIsoOfIso neutralι
  rw [SubgroupFunctor.IsRepresentedBy.identityComponentIso_hom_comp, Category.assoc]

theorem IsElliptic.map_iso (hx : IsElliptic hG x) :
    IsElliptic hH (rationalPoints.map e.hom x) := by
  intro ν hν
  have hc := (hx _ (hν.comp_iso (neutralIsoOfIso hG hH x e).symm)).comp_iso e
  rw [Category.assoc, Category.assoc, ← neutralIsoOfIso_fac, Iso.symm_hom,
    Iso.inv_hom_id_assoc] at hc
  exact hc

variable {hG x} {y : rationalPoints G}

theorem IsElliptic.of_isConj (hx : IsElliptic hG x) (h : IsConj x y) : IsElliptic hG y := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  have he : rationalPoints.map (G.innerIso g).hom x = g * x * g⁻¹ := by
    rw [rationalPoints.map_apply, comp_innerIso_hom, constantPoint_self]
  rw [← he]
  exact hx.map_iso _ _ _ _

end Field

section Places

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {S : Finset (Place F)} {K : Levels G} {x y : rationalPoints G}

/-- Change the outside conjugator by the inverse diagonal section. -/
theorem ConjugatesOutside.conj {g : AdelicGroupPoints F G} (hg : ConjugatesOutside S K x g)
    (a : rationalPoints G) : ConjugatesOutside S K (a * x * a⁻¹)
      (g * (AdelicGroupPoints.rational F G (rationalCoeffEquiv F G a))⁻¹) := by
  intro v hv
  have h := hg v hv
  unfold localSection at h ⊢
  simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  rwa [mul_assoc] at h

theorem invariantWeight_eq_of_isConj (hG : IsConnectedReductive G) (S : Finset (Place F))
    (K : Levels G) (h : IsConj x y) : invariantWeight hG S K x = invariantWeight hG S K y := by
  have transfer : ∀ {a b : rationalPoints G}, IsConj a b →
      (IsElliptic hG a ∧ ∃ g, ConjugatesOutside S K a g) →
      (IsElliptic hG b ∧ ∃ g, ConjugatesOutside S K b g) := by
    rintro a b hab ⟨ha, g, hg⟩
    refine ⟨ha.of_isConj hab, ?_⟩
    obtain ⟨c, rfl⟩ := isConj_iff.mp hab
    exact ⟨_, hg.conj c⟩
  classical
  unfold invariantWeight
  exact if_congr ⟨transfer h, transfer h.symm⟩ rfl rfl

end Places

end Langlands.Stabilization.Geometric.Descent
