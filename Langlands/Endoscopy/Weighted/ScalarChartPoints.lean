import Langlands.Endoscopy.Weighted.ScalarCocharacterPoints
import Langlands.Endoscopy.Weighted.ScalarInvariant
import Langlands.Endoscopy.Weighted.ToralConjugationProof

/-! # Comparing the two conjugation charts on points -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite GroupScheme RationalLie StableOrbit
open GeometricLie GroupScheme.TorusPointsTensorGalois ScalarTorusCup
open scoped CategoryTheory.MonObj RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {F E K L : Type u} [Field F] [Field E] [Field K] [Field L]
    [Algebra F E] [Algebra F K] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    {M : GroupScheme (Spec (CommRingCat.of F))}
    {N : GroupScheme (Spec (CommRingCat.of E))}
    {T V : CommGroupScheme (Spec (CommRingCat.of F))}
    {U W : CommGroupScheme (Spec (CommRingCat.of E))}

/-- Evaluate a geometric torus chart on a cocharacter. -/
theorem GeometricLie.ConjugatesTori.atUnit {r : T.toGrp ⟶ M} {v : V.toGrp ⟶ M}
    {g : Points K M} {c : baseChanged F K T ≅ baseChanged F K V}
    (h : ConjugatesTori K r v g c) (ν : cocharacterLattice (baseChanged F K T)) (x : Kˣ) :
    ScalarPoints.atUnit F K V (cocharacterLattice.congr c ν) x ≫ v.hom.hom =
      g * (ScalarPoints.atUnit F K T ν x ≫ r.hom.hom) * g⁻¹ := by
  let t := (Lie.affineBaseChangeEquiv F K T.toGrp K).symm (ScalarPoints.atUnit F K T ν x)
  have e := congrArg (Lie.affineBaseChangeEquiv F K M K) (h.apply K K t)
  dsimp only at e
  rw [← Category.assoc, affineBaseChangeEquiv_comp_baseChange, _root_.map_mul, _root_.map_mul,
    map_inv, affineBaseChangeEquiv_comp_baseChange,
    affineBaseChangeEquiv_constantPoint_sectionOver] at e
  unfold t at e
  rw [MulEquiv.apply_symm_apply] at e
  rw [ScalarPoints.atUnit_congr]
  exact e

namespace ScalarPoints
variable (j : K ≃ₐ[F] L) (i : (GroupScheme.baseChange (algebraBaseMap F E)).obj M ≅ N)

private theorem constant_extend (n : rationalPoints N) :
    N.constantPoint n ((algSpec (CommRingCat.of E)).obj (op (CommAlgCat.of E L))) =
      GaloisPoint.extend E L N (AffineWeil.sectionsCoeffEquiv E N n) := by
  have h : N.constantPoint n ((algSpec (CommRingCat.of E)).obj (op (CommAlgCat.of E E))) =
      AffineWeil.sectionsCoeffEquiv E N n := by
    apply Over.OverMorphism.ext
    rw [AffineWeil.sectionsCoeffEquiv_left]
    simp [GroupScheme.constantPoint]
    exact Category.id_comp _
  rw [← h]
  change _ = Lie.affineMap N (Algebra.ofId E L) _
  rw [Lie.affineMap_apply, GroupScheme.constantPoint_naturality]

theorem transport_conjugated (n : rationalPoints N) (t : Points K M) :
    transport j (conjugated i n).hom t =
      GaloisPoint.extend E L N (AffineWeil.sectionsCoeffEquiv E N n) * transport j i.hom t *
      (GaloisPoint.extend E L N (AffineWeil.sectionsCoeffEquiv E N n))⁻¹ := by
  change (Lie.affineBaseChangeEquiv F E M L).symm (Lie.affineMap M j.toAlgHom t) ≫
    (i.hom ≫ (N.innerIso n).hom).hom.hom = _
  rw [Grp.comp_hom_hom, ← Category.assoc, N.comp_innerIso_hom, constant_extend]
  rfl

variable [IsAffineHom N.X.hom] {y : Space N} (s : U.toGrp ⟶ N)
    (hs : (Lie.elementCentralizer N y.toMul).IsRepresentedBy s)

include hs in
/-- Conjugation on an abelian centralizer depends only on the transported vector. -/
theorem conjugation_eq (g h : Points L N)
    (he : g • (GeometricLie.extend L N y).val = h • (GeometricLie.extend L N y).val) (t : Points L U.toGrp) :
    g * (t ≫ s.hom.hom) * g⁻¹ = h * (t ≫ s.hom.hom) * h⁻¹ := by
  let a : isotropy (Points L N) (GeometricLie.extend L N y) := ⟨h⁻¹ * g, by
    change (h⁻¹ * g) • (GeometricLie.extend L N y).val = (GeometricLie.extend L N y).val
    rw [mul_smul, he, inv_smul_smul]⟩
  let b := centralizerPoints L N y s hs t
  have hc : a * b = b * a := by
    apply (centralizerEquiv L N y s hs).injective
    rw [_root_.map_mul, _root_.map_mul, mul_comm]
  have hc' : h⁻¹ * g * (t ≫ s.hom.hom) = (t ≫ s.hom.hom) * (h⁻¹ * g) := congrArg Subtype.val hc
  calc
    _ = h * (h⁻¹ * g * (t ≫ s.hom.hom)) * g⁻¹ := by group
    _ = _ := by rw [hc']; group

variable [IsAffineHom M.X.hom] {x : Space M}
    (r : T.toGrp ⟶ M) (a : baseChanged F E T ≅ U) (n : rationalPoints N)
    (ha : groupMap a ≫ s = (GroupScheme.baseChange (algebraBaseMap F E)).map r ≫ (conjugated i n).hom)
    (hy : n • scalarLie i x = y)
    (g : Points K M) (h : Points L N)
    (hg : transport j i.hom g • (GeometricLie.extend L N (scalarLie i x)).val = h • (GeometricLie.extend L N y).val)

include hs ha hy hg in
/-- The adjustment of the rational base cancels in the conjugation chart. -/
theorem conjugation_transport (t : Points K T.toGrp) :
    h * (transport (M := T.toGrp) j (groupMap a) t ≫ s.hom.hom) * h⁻¹ =
      transport j i.hom (g * (t ≫ r.hom.hom) * g⁻¹) := by
  let p := GaloisPoint.extend E L N (AffineWeil.sectionsCoeffEquiv E N n)
  have hp : p • (GeometricLie.extend L N (scalarLie i x)).val = (GeometricLie.extend L N y).val := by
    rw [← hy, extend_smul]
  have hd : h • (GeometricLie.extend L N y).val = (transport j i.hom g * p⁻¹) • (GeometricLie.extend L N y).val := by
    rw [mul_smul, ← hp, inv_smul_smul, hg, hp]
  rw [conjugation_eq s hs h _ hd, target j (conjugated i n).hom _ r s ha, transport_conjugated,
    _root_.map_mul, _root_.map_mul, map_inv]
  unfold p
  group

variable (v : V.toGrp ⟶ M) (w : W.toGrp ⟶ N) [Mono w.hom.hom]
    (d : baseChanged F E V ≅ W)
    (hd : (GroupScheme.baseChange (algebraBaseMap F E)).map v ≫ i.hom = groupMap d ≫ w)
    (c : baseChanged F K T ≅ baseChanged F K V) (c' : baseChanged E L U ≅ baseChanged E L W)
    (hc : ConjugatesTori K r v g c) (hc' : ConjugatesTori L s w h c')

include hs ha hy hg hd hc hc' in
/-- The chart square on points coming from cocharacters of the two centralizers. -/
theorem chart_point (ν : cocharacterLattice (baseChanged F K T))
    (ν' : cocharacterLattice (baseChanged E L U)) (z : Kˣ) (z' : Lˣ)
    (hz : transport (M := T.toGrp) j (groupMap a) (atUnit F K T ν z) = atUnit E L U ν' z') :
    transport (M := V.toGrp) j (groupMap d) (atUnit F K V (cocharacterLattice.congr c ν) z) =
      atUnit E L W (cocharacterLattice.congr c' ν') z' := by
  apply (cancel_mono w.hom.hom).mp
  rw [target j i.hom _ v w hd.symm, hc.atUnit, hc'.atUnit, ← hz]
  exact (conjugation_transport j i s hs r a n ha hy g h hg _).symm

variable {P : Type u} [Field P] [Algebra F P] [Algebra E P] [IsScalarTower F E P]
    [Algebra P K] [IsScalarTower F P K] [Algebra P L] [IsScalarTower E P L]
    [Algebra K L] [IsScalarTower F K L]

/-- Extend a geometric cocharacter, then identify the reference torus over the upper field. -/
def geometricCocharacter (L : Type u) [Field L] [Algebra F L] [Algebra E L]
    [IsScalarTower F E L] [Algebra K L] [IsScalarTower F K L] (d : baseChanged F E V ≅ W) :
    cocharacterLattice (baseChanged F K V) →+ cocharacterLattice (baseChanged E L W) :=
  (cocharacterLattice.congr (factor d L)).toAddMonoidHom.comp
    (cocharacterLattice.towerExtension F K L V)

include hs ha hy hg hd hc hc' in
/-- The two ways from finite centralizer cocharacters to the upper pinned
torus have the same integral pairings with all its characters. -/
theorem chart_pairing [Infinite P] (hj : ∀ z : P, j (algebraMap P K z) = algebraMap P L z)
    (hK : ∀ z, j z = algebraMap K L z) (ν : cocharacterLattice (baseChanged F P T))
    (χ : characterLattice (baseChanged E L W)) :
    latticePairing _ χ (geometricCocharacter L d (cocharacterLattice.congr c
          (cocharacterLattice.towerExtension F P K T ν))) =
      latticePairing _ χ (cocharacterLattice.congr c'
        (cocharacterLattice.towerExtension E P L U (cocharacterLattice.congr (factor a P) ν))) := by
  apply pairing_of_atUnit (F := E) (K := L) (T := W) P _ χ
  intro z
  have ht := chart_point j i s hs r a n ha hy g h hg v w d hd c c' hc hc' _ _ _ _
    (transport_atUnit a j hj ν z)
  rw [transport_geometric d j hK] at ht
  have hz : Units.map (algebraMap K L).toMonoidHom (Units.map (algebraMap P K).toMonoidHom z) =
      Units.map (algebraMap P L).toMonoidHom z :=
    Units.ext ((hK (algebraMap P K z)).symm.trans (hj z))
  rw [hz] at ht
  exact ht

end ScalarPoints
end Langlands.Endoscopy.Weighted
