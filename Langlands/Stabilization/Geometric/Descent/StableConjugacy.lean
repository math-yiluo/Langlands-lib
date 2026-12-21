import Langlands.Stabilization.Geometric.Descent.ConnectedCentralizer
import Langlands.Stabilization.TwistedElliptic.StableConjugacy
import Langlands.GroupScheme.AlgebraicGaloisPointDescent

/-! # Stable conjugacy using the neutral component -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme hiding geometricPoint
open GroupScheme.GaloisPointComparison GroupScheme.GaloisPoint
open TwistedElliptic (Geom Gal geometricPoint)

variable {F : Type u} [Field F] {G Q : GroupScheme (Spec (CommRingCat.of F))}

/-- Map on geometric points. -/
abbrev geomMap (q : G ⟶ Q) : Geom G →* Geom Q :=
  G.affinePointsTarget q (CommAlgCat.of F (AlgebraicClosure F))

theorem geometricPoint_map (q : G ⟶ Q) (x : rationalPoints G) :
    geometricPoint (rationalPoints.map q x) = geomMap q (geometricPoint x) := by
  unfold geometricPoint
  rw [rationalCoeffEquiv_map]
  exact DFunLike.congr_fun (affinePointsTarget_naturality G q
    (CommAlgCat.ofHom (Algebra.ofId F (AlgebraicClosure F)))) _

theorem geomMap_conjugate (q : G ⟶ Q) (σ : Gal F) (g : Geom G) :
    geomMap q (conjugate F (AlgebraicClosure F) G σ g) =
      conjugate F (AlgebraicClosure F) Q σ (geomMap q g) :=
  (DFunLike.congr_fun (affinePointsTarget_naturality G q (CommAlgCat.ofHom σ.toAlgHom)) g).symm

theorem conjugate_geometricPoint (σ : Gal F) (x : rationalPoints G) :
    conjugate F (AlgebraicClosure F) G σ (geometricPoint x) = geometricPoint x :=
  conjugate_extend F (AlgebraicClosure F) G σ _

theorem geometricPoint_injective (hG : IsConnectedReductive G) :
    Function.Injective (geometricPoint (G := G)) := by
  let := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  exact (extend_injective F (AlgebraicClosure F) G).comp (rationalCoeffEquiv F G).injective

variable [CharZero F]

theorem exists_geometricPoint_of_fixed (hG : IsConnectedReductive G) (g : Geom G)
    (hg : ∀ σ : Gal F, conjugate F (AlgebraicClosure F) G σ g = g) :
    ∃ x : rationalPoints G, geometricPoint x = g := by
  let := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨y, rfl⟩ := (mem_range_extend_iff_algebraic F (AlgebraicClosure F) G g).mpr hg
  exact ⟨(rationalCoeffEquiv F G).symm y, by simp [geometricPoint]⟩

/-- The geometric points of the connected centralizer in the ambient group. -/
def geomNeutral (hG : IsConnectedReductive G) (x : rationalPoints G) : Subgroup (Geom G) :=
  (SubgroupFunctor.range (neutralι hG x)).carrier (Over.mk (baseMap F (AlgebraicClosure F)))

/-- Stable conjugacy for the semisimple parts in geometric descent. A transporter
from `x` to `y` must have Galois discrepancies in the connected centralizer
of `x`. This test is intended for semisimple `x`. -/
def StableConjugate (hG : IsConnectedReductive G) (x y : rationalPoints G) : Prop :=
  ∃ g : Geom G, g⁻¹ * geometricPoint x * g = geometricPoint y ∧
    ∀ σ : Gal F, g * (conjugate F (AlgebraicClosure F) G σ g)⁻¹ ∈ geomNeutral hG x

omit [CharZero F] in
theorem mem_geometricCentralizer_iff (x : rationalPoints G) (g : Geom G) :
    g ∈ (G.pointCentralizer x).carrier (Over.mk (baseMap F (AlgebraicClosure F))) ↔
      g * geometricPoint x = geometricPoint x * g := by
  have he : toUnit (Over.mk (baseMap F (AlgebraicClosure F))) ≫ x = geometricPoint x := by
    apply Over.OverMorphism.ext
    change baseMap F (AlgebraicClosure F) ≫ x.left =
      baseMap F (AlgebraicClosure F) ≫ (rationalCoeffEquiv F G x).left
    rw [rationalCoeffEquiv_left]
  rw [mem_pointCentralizer, he]

theorem geomNeutral_commute {hG : IsConnectedReductive G} {x : rationalPoints G}
    {g : Geom G} (hg : g ∈ geomNeutral hG x) : g * geometricPoint x = geometricPoint x * g := by
  apply (mem_geometricCentralizer_iff x g).mp
  rw [← (fullCentralizer hG x).represents.2]
  obtain ⟨c, rfl⟩ := SubgroupFunctor.mem_range.mp hg
  exact SubgroupFunctor.mem_range.mpr ⟨c ≫ (identityComponentι (fullCentralizer hG x).group).hom.hom,
    by simp [neutralι]⟩

theorem StableConjugate.geometric {hG : IsConnectedReductive G} {x y : rationalPoints G}
    (h : StableConjugate hG x y) : IsConj (geometricPoint x) (geometricPoint y) := by
  obtain ⟨g, hg, -⟩ := h
  exact isConj_iff.mpr ⟨g⁻¹, by rwa [inv_inv]⟩

theorem stableConjugate_of_isConj (hG : IsConnectedReductive G) {x y : rationalPoints G}
    (h : IsConj x y) : StableConjugate hG x y := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  refine ⟨(geometricPoint g)⁻¹, by simp [geometricPoint], fun σ => ?_⟩
  simp [geometricPoint]

theorem stableConjugate_iff_isConj (hG : IsConnectedReductive G) (x y : rationalPoints G)
    (hc : IsConnectedReductive (fullCentralizer hG x).group) :
    StableConjugate hG x y ↔ IsConj (geometricPoint x) (geometricPoint y) := by
  refine ⟨StableConjugate.geometric, fun h => ?_⟩
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  refine ⟨g⁻¹, by rwa [inv_inv], fun σ => ?_⟩
  rw [geomNeutral, (ConnectedCentralizer.neutral_represents hG x hc).2, mem_geometricCentralizer_iff,
    map_inv, inv_inv]
  have h₁ := mul_inv_eq_iff_eq_mul.mp hg
  have h₂ := congrArg (conjugate F (AlgebraicClosure F) G σ) h₁
  simp only [map_mul, conjugate_geometricPoint] at h₂
  have h₃ : g⁻¹ * geometricPoint y = geometricPoint x * g⁻¹ :=
    inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc, hg])
  rw [mul_assoc, h₂, ← mul_assoc, h₃, mul_assoc]

end Langlands.Stabilization.Geometric.Descent
