import Langlands.Endoscopy.Weighted.PinnedOrigins
import Langlands.Endoscopy.Weighted.OrdinaryEvaluation
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Ordinary charts for jointly diagonalized origins -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite GroupScheme GeometricLie
open Nonstandard Langlands.Ngo.Nonstandard Langlands.Ngo LocalDuality
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GeometricLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 10000

namespace GeometricLie
variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))}
    {T T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (n : rationalPoints M)

/-- The image of a rational point in the group acting on the geometric Lie algebra. -/
def rationalImage : Points K M :=
  GaloisPoint.extend F K M (AffineWeil.sectionsCoeffEquiv F M n)

theorem rationalImage_fixed (σ : Gal(K/F)) : σ • rationalImage K n = rationalImage K n :=
  GaloisPoint.conjugate_extend F K M σ _

theorem rationalImage_constant :
    M.constantPoint n ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) =
      rationalImage K n := by
  have h : M.constantPoint n ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F))) =
      AffineWeil.sectionsCoeffEquiv F M n := by
    apply Over.OverMorphism.ext
    rw [AffineWeil.sectionsCoeffEquiv_left]
    simp [GroupScheme.constantPoint]
    exact Category.id_comp _
  rw [rationalImage, ← h]
  change _ = Lie.affineMap M (Algebra.ofId F K) _
  rw [Lie.affineMap_apply, GroupScheme.constantPoint_naturality]

theorem rationalImage_section :
    sectionOver K (rationalImage K n) = baseChangeBasePoint (algebraBaseMap F K) M n := by
  unfold sectionOver
  apply (AffineWeil.sectionsCoeffEquiv _ _).injective
  rw [MulEquiv.apply_symm_apply]
  apply (Lie.affineBaseChangeEquiv F K M K).injective
  rw [MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left, baseChangeBasePoint_fst]
  change (Lie.affineMap M (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F M n)).left = _
  rw [Lie.affineMap_apply, Over.comp_left, AffineWeil.sectionsCoeffEquiv_left]
  rfl

theorem ConjugatesTori.shift {j : T.toGrp ⟶ M} {j₀ : T₀.toGrp ⟶ M} {g : Points K M}
    {c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T₀}
    (hc : ConjugatesTori K j j₀ g c) :
    ConjugatesTori K (j ≫ (M.innerIso n).inv) j₀ (g * rationalImage K n) c := by
  have hm : sectionOver K (g * rationalImage K n) =
      sectionOver K g * baseChangeBasePoint (algebraBaseMap F K) M n := by
    rw [← rationalImage_section, sectionOver, map_mul, map_mul]
    rfl
  unfold ConjugatesTori at hc ⊢
  dsimp only at hc ⊢
  rw [hc, Functor.map_comp, hm, innerIso_mul_hom, Category.assoc, ← Category.assoc
    _ (((GroupScheme.baseChange (algebraBaseMap F K)).obj M).innerIso
      (baseChangeBasePoint (algebraBaseMap F K) M n)).hom,
    ← baseChange_innerIso_hom, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

variable [IsAffineHom M.X.hom]

theorem centralizer_shift {x : RationalLie.Space M} {j : T.toGrp ⟶ M}
    (h : (Lie.elementCentralizer M (n • x).toMul).IsRepresentedBy j) :
    (Lie.elementCentralizer M x.toMul).IsRepresentedBy (j ≫ (M.innerIso n).inv) := by
  have he : Lie.targetMap (M.innerIso n).hom F x.toMul = (n • x).toMul := by
    apply Additive.ofMul.injective
    change Lie.targetMapLinear (M.innerIso n).hom F x = n • x
    rw [Lie.targetMapLinear_innerIso, rationalImage_constant]
    have hid : rationalImage F n = AffineWeil.sectionsCoeffEquiv F M n := by
      rw [← rationalImage_constant]
      apply Over.OverMorphism.ext
      rw [AffineWeil.sectionsCoeffEquiv_left]
      simp [GroupScheme.constantPoint]
      exact Category.id_comp _
    rw [hid]
    rfl
  rw [← he] at h
  rw [← Lie.elementCentralizer_comap_iso (M.innerIso n) x.toMul]
  exact h.comp_iso (M.innerIso n).symm

end GeometricLie

namespace LocalLieFamily.OrdinaryChart
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b b' : RegularParameter π ρ S} {X Y : ToralPoint D (SeparableClosure F)}
local notation "K" => SeparableClosure F

/-- Choose an ordinary chart using a prescribed diagonalizer. -/
theorem atPoint (hb : toralOrbit S X = b.val) (hx : ToralRegular X)
    {g : Points K C.M} (hg : C.Diagonalizes (U.y b) X g) :
    ∃ A : U.OrdinaryChart b X, A.g = g := by
  obtain ⟨T, j, hm, hj, c, hc, -⟩ := hg.chart hx
  obtain ⟨ξ, ht, he⟩ := hg
  obtain ⟨d, hd, -⟩ := (torusDuality F K T hm.1).1.2.2.1
  have : IsClosedImmersion j.hom.hom.left := hm.2.1
  let : IsAffine T.X.left := isAffine_of_isAffineHom j.hom.hom.left
  exact ⟨⟨hb, T, j, hj, hm, g, ⟨ξ, _, ht, C.L.regular hx⟩, rfl, he, c, hc, d, hd⟩, rfl⟩

variable (A : U.OrdinaryChart b X) (n : rationalPoints C.M)
    (hb' : toralOrbit S Y = b'.val) (hx : ToralRegular X) (hy : ToralRegular Y)
    (hg : C.Diagonalizes (n • U.y b') Y A.g)

theorem diagonalizes : C.Diagonalizes (U.y b) X A.g :=
  ⟨A.z.ξ, A.hz ▸ A.z.tangent, A.hg⟩

include hx hy hg in
theorem shift_centralizer :
    (Lie.elementCentralizer C.M (U.y b').toMul).IsRepresentedBy
      (A.j ≫ (C.M.innerIso n).inv) := by
  have h : C.JointDiagonalization X Y (U.y b) (n • U.y b') :=
    ⟨hx, hy, A.g, A.diagonalizes, hg⟩
  apply centralizer_shift
  rw [← h.centralizer_eq]
  exact A.hj

include hg in
theorem shift_diagonalizes :
    C.Diagonalizes (U.y b') Y (A.g * rationalImage K n) := by
  apply LocalLevi.diagonalizes_iff.mpr
  change (A.g * rationalImage K n) • (extend K C.M (U.y b')).val = _
  rw [mul_smul, rationalImage, ← extend_smul]
  exact LocalLevi.diagonalizes_iff.mp hg

set_option maxHeartbeats 800000 in
/-- Use the very same torus, lattice coordinates and local duality map for
the second origin, adjusting its inclusion by rational conjugation. -/
def shift (hb' : toralOrbit S Y = b'.val) (hx : ToralRegular X) (hy : ToralRegular Y)
    (hg : C.Diagonalizes (n • U.y b') Y A.g) : U.OrdinaryChart b' Y where
  hx := hb'
  T := A.T
  j := A.j ≫ (C.M.innerIso n).inv
  hj := A.shift_centralizer n hx hy hg
  hm := A.hm.comp_iso (C.M.innerIso n).symm
  g := A.g * rationalImage K n
  z := ⟨(A.shift_diagonalizes n hg).choose, C.L.coordinates Y,
    (A.shift_diagonalizes n hg).choose_spec.1, C.L.regular hy⟩
  hz := rfl
  hg := (A.shift_diagonalizes n hg).choose_spec.2
  c := A.c
  conj := A.conj.shift K n
  d := A.d
  hd := A.hd

end LocalLieFamily.OrdinaryChart
end Langlands.Endoscopy.Weighted
