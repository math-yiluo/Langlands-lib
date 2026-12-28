import Langlands.Endoscopy.Weighted.FacetGeometricSplit
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Torus.FrobeniusConjugate
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.Descent.ClosedSubgroups

/-! # Frobenius descent of closed homomorphisms from split tori -/

noncomputable section

universe u r

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.Descent.GaloisHom

variable {k L : Type u} [Field k] [Fintype k] [Field L] [Algebra k L] [IsGalois k L]
    {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- Over a finite field, compatibility with the Frobenius automorphism alone
descends a homomorphism of affine group schemes. -/
theorem exists_hom_of_frobenius
    (f : (GroupScheme.baseChange (algebraBaseMap k L)).obj G ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj H)
    (hf : (GroupScheme.baseChange
          (galoisBaseMap k L (FiniteField.frobeniusAlgEquivOfAlgebraic k L))).map f ≫
          (descentBaseChangeIso (algebraBaseMap k L)
            (galoisBaseMap k L (FiniteField.frobeniusAlgEquivOfAlgebraic k L))
            (galoisBaseMap_over k L (FiniteField.frobeniusAlgEquivOfAlgebraic k L)) H).hom =
        (descentBaseChangeIso (algebraBaseMap k L)
          (galoisBaseMap k L (FiniteField.frobeniusAlgEquivOfAlgebraic k L))
          (galoisBaseMap_over k L (FiniteField.frobeniusAlgEquivOfAlgebraic k L)) G).hom ≫ f) :
    ∃ f₀ : G ⟶ H, (GroupScheme.baseChange (algebraBaseMap k L)).map f₀ = f := by
  let b := algebraBaseMap k L
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  let g : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj (G ⊗ H) :=
    HomScheme.graphHom f ≫ (baseChangeTensorIso b G H).inv
  have hfst : g ≫ (GroupScheme.baseChange b).map (CartesianMonoidalCategory.fst G H) = 𝟙 _ := by
    simp only [g, Category.assoc, baseChangeTensorIso_inv_map_fst]
    exact HomScheme.graphHom_fst f
  have hsnd : g ≫ (GroupScheme.baseChange b).map (CartesianMonoidalCategory.snd G H) = f := by
    simp only [g, Category.assoc, baseChangeTensorIso_inv_map_snd, HomScheme.graphHom_snd]
  let : IsSeparated ((GroupScheme.baseChange b).obj H).X.hom :=
    inferInstanceAs (IsSeparated (pullback.snd H.X.hom b))
  have hg : IsClosedSubgroup g :=
    (show IsClosedSubgroup (HomScheme.graphHom f) from
      HomScheme.isClosedImmersion_graphHom f).comp_iso (baseChangeTensorIso b G H).symm
  have hginv : SubgroupFunctor.range (radicalGaloisHom g σ) = SubgroupFunctor.range g := by
    change SubgroupFunctor.range
      ((GroupScheme.baseChange (galoisBaseMap k L σ)).map g ≫
        (descentBaseChangeIso b (galoisBaseMap k L σ) (galoisBaseMap_over k L σ)
          (G ⊗ H)).hom) = _
    rw [graphHom_descent b _ _ G H f g hfst hsnd hf]
    exact SubgroupFunctor.range_iso_comp _ _
  let : IsAffineHom (G ⊗ H).X.hom := by
    change IsAffineHom (pullback.fst G.X.hom H.X.hom ≫ G.X.hom)
    let : IsAffineHom (pullback.fst G.X.hom H.X.hom) :=
      MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom H.X.hom)
    infer_instance
  obtain ⟨R, j, r, _, _, hr⟩ :=
    GaloisInvariantClosedSubgroup.exists_descent_of_frobenius hg hginv
  let p : R ⟶ G := j ≫ CartesianMonoidalCategory.fst G H
  have hp : (GroupScheme.baseChange b).map p = r.hom := by
    rw [Functor.map_comp, hr, Category.assoc, hfst, Category.comp_id]
  let : Surjective b := (fieldExtension_fpqc k L).1
  let : Flat b := (fieldExtension_fpqc k L).2.1
  let : QuasiCompact b := (fieldExtension_fpqc k L).2.2
  let : IsIso ((GroupScheme.baseChange b).map p) := by rw [hp]; infer_instance
  let : IsIso p := isIso_of_baseChange b p
  refine ⟨inv p ≫ j ≫ CartesianMonoidalCategory.snd G H, ?_⟩
  apply (cancel_epi ((GroupScheme.baseChange b).map p)).mp
  rw [← Functor.map_comp]
  simp only [IsIso.hom_inv_id_assoc]
  rw [Functor.map_comp, hr, Category.assoc, hsnd, hp]

end Langlands.GroupScheme.Descent.GaloisHom

namespace Langlands.Endoscopy.Weighted.Facet

open Langlands.GroupScheme
open scoped GeometricLie

variable {k : Type r} [Field k]

local notation "kbar" => AlgebraicClosure k
local notation "bK" => algebraBaseMap k (AlgebraicClosure k)
local notation "σF" => FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
local notation "aF" => galoisBaseMap k (AlgebraicClosure k)
  (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))
local notation "dF" G => descentBaseChangeIso (algebraBaseMap k (AlgebraicClosure k))
  (galoisBaseMap k (AlgebraicClosure k)
    (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)))
  (galoisBaseMap_over k (AlgebraicClosure k)
    (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))) G
local notation "φ" G => Lie.affineBaseChangeEquiv k (AlgebraicClosure k) G (AlgebraicClosure k)

/-- The arithmetic Frobenius is the Frobenius automorphism of the algebraic closure. -/
theorem arithmeticFrobenius_eq_frobeniusAlgEquivOfAlgebraic [Fintype k] :
    arithmeticFrobenius k = FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) := by
  unfold arithmeticFrobenius
  congr
  exact Subsingleton.elim _ _

/-- On a geometric point, the arithmetic Frobenius precomposes with `Spec` of the
Frobenius automorphism. -/
theorem arithmeticFrobenius_smul_left [Fintype k] {M : GroupScheme (Spec (CommRingCat.of k))}
    (y : GeometricLie.Points (AlgebraicClosure k) M) :
    (arithmeticFrobenius k • y).left = aF ≫ y.left := by
  rw [arithmeticFrobenius_eq_frobeniusAlgEquivOfAlgebraic]
  rfl

@[reassoc] private theorem baseChange_map_left_fst' {T S B : Scheme.{r}} (p : T ⟶ S)
    (q : S ⟶ B) {H H' : GroupScheme B}
    (a : (GroupScheme.baseChange q).obj H ⟶ (GroupScheme.baseChange q).obj H') :
    ((GroupScheme.baseChange p).map a).hom.hom.left ≫ pullback.fst (pullback.snd H'.X.hom q) p =
      pullback.fst (pullback.snd H.X.hom q) p ≫ a.hom.hom.left :=
  pullback.lift_fst _ _ _

set_option maxHeartbeats 1600000 in
/-- Compatibility of a homomorphism with the arithmetic Frobenius on geometric
points gives its compatibility with the Frobenius descent isomorphisms. -/
theorem frobenius_descent_comm_of_points [Fintype k]
    {S G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [IsReduced ((GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj S).X.left]
    [LocallyOfFiniteType
      ((GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj S).X.hom]
    (f : (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj S ⟶
      (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj G)
    (h : ∀ x : GeometricLie.Points (AlgebraicClosure k) S,
      Lie.affineBaseChangeEquiv k (AlgebraicClosure k) G (AlgebraicClosure k)
          ((Lie.affineBaseChangeEquiv k (AlgebraicClosure k) S (AlgebraicClosure k)).symm
            (arithmeticFrobenius k • x) ≫ f.hom.hom) =
        arithmeticFrobenius k • Lie.affineBaseChangeEquiv k (AlgebraicClosure k) G
          (AlgebraicClosure k)
          ((Lie.affineBaseChangeEquiv k (AlgebraicClosure k) S (AlgebraicClosure k)).symm x ≫
            f.hom.hom)) :
    (GroupScheme.baseChange (galoisBaseMap k (AlgebraicClosure k)
        (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)))).map f ≫
      (descentBaseChangeIso (algebraBaseMap k (AlgebraicClosure k))
        (galoisBaseMap k (AlgebraicClosure k)
          (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)))
        (galoisBaseMap_over k (AlgebraicClosure k)
          (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))) G).hom =
    (descentBaseChangeIso (algebraBaseMap k (AlgebraicClosure k))
        (galoisBaseMap k (AlgebraicClosure k)
          (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)))
        (galoisBaseMap_over k (AlgebraicClosure k)
          (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))) S).hom ≫ f := by
  have hQ : ((algSpec (CommRingCat.of kbar)).obj
      (Opposite.op (CommAlgCat.of kbar kbar))).hom = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (algebraMap kbar kbar)) = 𝟙 _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  rw [← Iso.inv_comp_eq]
  apply Grp.hom_ext
  let : IsSeparated ((GroupScheme.baseChange bK).obj G).X.hom :=
    inferInstanceAs (IsSeparated (pullback.snd G.X.hom bK))
  apply hom_ext_rationalPoints
  intro z
  apply (baseChangeBasePointsEquiv bK G).injective
  apply Over.OverMorphism.ext
  rw [baseChangeBasePointsEquiv_left, baseChangeBasePointsEquiv_left]
  simp only [Grp.comp_hom_hom, Over.comp_left, Category.assoc]
  rw [descentBaseChangeIso_hom_fst, baseChange_map_left_fst'_assoc]
  -- the geometric point `z` as an affine point, and its Frobenius preimage
  obtain ⟨z', hz'⟩ : ∃ z' : Lie.AffinePoints ((GroupScheme.baseChange bK).obj S) kbar,
      z'.left = z.left :=
    ⟨Over.homMk z.left (by rw [hQ]; exact Over.w z), rfl⟩
  obtain ⟨y₀, hy⟩ : ∃ y₀ : GeometricLie.Points kbar S,
      arithmeticFrobenius k • y₀ = (φ S) z' :=
    ⟨(arithmeticFrobenius k)⁻¹ • (φ S) z', smul_inv_smul _ _⟩
  have h2 : (dF S).inv.hom.hom.left ≫ (dF S).hom.hom.hom.left = 𝟙 _ :=
    congrArg (fun e => e.hom.hom.left) (dF S).inv_hom_id
  have hu : z.left ≫ (dF S).inv.hom.hom.left ≫
      pullback.snd (pullback.snd S.X.hom bK) aF = 𝟙 _ := by
    have := Over.w (z ≫ (dF S).inv.hom.hom)
    simp only [Over.comp_left, Category.assoc] at this
    exact this
  have hv : ((φ S).symm y₀).left ≫ pullback.snd S.X.hom bK = 𝟙 _ :=
    (Over.w ((φ S).symm y₀)).trans hQ
  have hR : ((φ S).symm y₀).left ≫ pullback.fst S.X.hom bK = y₀.left := by
    have := Lie.affineBaseChangeEquiv_left k kbar S kbar ((φ S).symm y₀)
    rw [MulEquiv.apply_symm_apply] at this
    exact this.symm
  have hR' : aF ≫ y₀.left = z.left ≫ pullback.fst S.X.hom bK := by
    have := arithmeticFrobenius_smul_left y₀
    rw [hy, Lie.affineBaseChangeEquiv_left k kbar S kbar z', hz'] at this
    exact this.symm
  have key : z.left ≫ (dF S).inv.hom.hom.left ≫ pullback.fst (pullback.snd S.X.hom bK) aF =
      aF ≫ ((φ S).symm y₀).left := by
    apply pullback.hom_ext
    · simp only [Category.assoc]
      rw [← descentBaseChangeIso_hom_fst bK aF (galoisBaseMap_over k kbar σF) S,
        reassoc_of% h2]
      exact hR'.symm.trans (congrArg (fun t => aF ≫ t) hR.symm)
    · simp only [Category.assoc]
      rw [pullback.condition (f := pullback.snd S.X.hom bK) (g := aF), reassoc_of% hu]
      exact (Category.comp_id _).symm.trans (congrArg (fun t => aF ≫ t) hv).symm
  have hh := congrArg Over.Hom.left (h y₀)
  rw [arithmeticFrobenius_smul_left, Lie.affineBaseChangeEquiv_left k kbar G kbar,
    Lie.affineBaseChangeEquiv_left k kbar G kbar, hy, MulEquiv.symm_apply_apply,
    Over.comp_left, Over.comp_left, hz'] at hh
  simp only [Category.assoc] at hh
  exact ((reassoc_of% key) (f.hom.hom.left ≫ pullback.fst G.X.hom bK)).trans hh.symm

/-- Over a finite field `k`, a closed homomorphism from the geometric fibre of a
split torus that commutes with the arithmetic Frobenius on geometric points
descends to a closed homomorphism over `k`. -/
theorem splitTorusHom_descent [Finite k]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (hs : IsSplitTorus S.toGrp)
    (f : (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj S.toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj G)
    (hf : IsClosedSubgroup f)
    (h : ∀ x : GeometricLie.Points (AlgebraicClosure k) S.toGrp,
      Lie.affineBaseChangeEquiv k (AlgebraicClosure k) G (AlgebraicClosure k)
          ((Lie.affineBaseChangeEquiv k (AlgebraicClosure k) S.toGrp (AlgebraicClosure k)).symm
            (arithmeticFrobenius k • x) ≫ f.hom.hom) =
        arithmeticFrobenius k • Lie.affineBaseChangeEquiv k (AlgebraicClosure k) G
          (AlgebraicClosure k)
          ((Lie.affineBaseChangeEquiv k (AlgebraicClosure k) S.toGrp
            (AlgebraicClosure k)).symm x ≫ f.hom.hom)) :
    ∃ g : S.toGrp ⟶ G, IsClosedSubgroup g ∧
      (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).map g = f := by
  let : Fintype k := Fintype.ofFinite k
  let : IsAffineHom S.toGrp.X.hom := hs.isAffineHom
  let : Smooth S.toGrp.X.hom := hs.smooth
  let : Smooth ((GroupScheme.baseChange bK).obj S.toGrp).X.hom := by
    change Smooth (pullback.snd S.toGrp.X.hom bK)
    infer_instance
  let : IsReduced ((GroupScheme.baseChange bK).obj S.toGrp).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field kbar _
      ((GroupScheme.baseChange bK).obj S.toGrp).X.hom
  obtain ⟨g, hg⟩ := Langlands.GroupScheme.Descent.GaloisHom.exists_hom_of_frobenius f
    (frobenius_descent_comm_of_points f h)
  refine ⟨g, ?_, hg⟩
  let : Flat bK := (fieldExtension_fpqc k kbar).2.1
  let : Surjective bK := (fieldExtension_fpqc k kbar).1
  let : IsAffine S.toGrp.X.left := isAffine_of_isAffineHom S.toGrp.X.hom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  apply IsClosedSubgroup.of_baseChange_of_isAffine bK
  rw [hg]
  exact hf

end Langlands.Endoscopy.Weighted.Facet
