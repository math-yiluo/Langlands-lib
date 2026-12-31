import Langlands.GroupScheme.Dynamic.NormalizedLimits
import Langlands.GroupScheme.Rational.GenericMinimalParabolicProof
import Langlands.GroupScheme.Rational.RationalCocharacterRealization
import Langlands.GroupScheme.Rational.SplitTorusFactorization

/-! # Minimality from the centralizer of the cocharacter -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Endoscopy.Weighted.Facet

set_option backward.isDefEq.respectTransparency false

/-- A cocharacter with the same centralizer as a maximal split torus defines
    a minimal rational parabolic, with its canonical closed representative. -/
theorem isMinimalParabolicSubgroup_of_centralizer
    {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (hG : IsConnectedReductive G) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {a : T.toGrp ⟶ G} (ha : IsMaximalSplitTorus a)
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (hχ : Dynamic.centralizer χ = torusCentralizer a) :
    IsMinimalParabolicSubgroup (Dynamic.Affine.parabolicHom χ) := by
  let _ : IsAffineHom G.X.hom := hG.isAffineHom
  let _ : Smooth G.X.hom := hG.smooth
  have hle : SubgroupFunctor.range χ ≤ torusCentralizer a :=
    (Dynamic.range_le_centralizer χ).trans hχ.le
  obtain ⟨f, hf⟩ := ha.exists_factor_of_commute isSplitTorus_gm χ (fun U x y => by
    have hx : x ≫ χ.hom.hom ∈ (torusCentralizer a).carrier U :=
      hle U (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)
    simpa only [Category.id_comp] using hx U (𝟙 U) y)
  let ν : cocharacterLattice T := Additive.ofMul f
  have he : CommGroupScheme.groupHom ν ≫ a = χ := hf
  have hν := RationalCocharacter.isGenericCocharacter_of_centralizer_eq_torusCentralizer
    ha.1.1 a ν (by rw [he, hχ])
  have hmin := genericMinimalParabolic F G hG T a ha ν hν
  rw [he] at hmin
  have hrep := Dynamic.Affine.isRepresentedBy_parabolicHom χ
  refine ⟨Dynamic.Affine.isParabolicSubgroup_parabolicHom_of_parabolicDynamic
    parabolicDynamic hG χ, fun Q j hj hjle => ?_⟩
  rw [hrep.2] at hjle ⊢
  exact hmin.2 _ ⟨Q, j, hj, rfl⟩ hjle

end Langlands.Endoscopy.Weighted.Facet
