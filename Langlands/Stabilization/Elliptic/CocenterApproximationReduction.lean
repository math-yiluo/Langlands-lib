import Langlands.Stabilization.Elliptic.GeometricAdeleGalois
import Langlands.Stabilization.Elliptic.CocenterApproximation
import Langlands.Global.AdelicCocenterFactorization
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.GroupScheme.Derived.MaximalTorusProductSurjectivityProof
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints

/-! # Cocenter approximation from the adelic factorization of the cocenter -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GroupScheme.TensorGaloisPoint

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped TensorProduct

universe u

set_option backward.isDefEq.respectTransparency false

/-- For a possibly infinite Galois extension `K/k`, the tensors in `K ⊗ A` fixed by every
coefficient automorphism are the image of `A`. -/
theorem mem_range_includeRight_iff_of_isGalois (k K : Type u) [Field k] [Field K] [Algebra k K]
    [IsGalois k K] (A : Type u) [CommRing A] [Algebra k A] (x : K ⊗[k] A) :
    x ∈ (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).range ↔
      ∀ σ : K ≃ₐ[k] K, coefficientConjugate k K A σ x = x := by
  classical
  constructor
  · rintro ⟨a, rfl⟩ σ
    simp [Algebra.TensorProduct.includeRight_apply]
  · intro hx
    let b := Module.Free.chooseBasis k A
    let v := (b.baseChange K).repr x
    have hv : ∀ i, v i ∈ Set.range (algebraMap k K) := by
      intro i
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
      intro σ
      change σ ((b.baseChange K).repr x i) = (b.baseChange K).repr x i
      rw [← repr_coefficientConjugate, hx σ]
    choose c hc using hv
    refine ⟨∑ i ∈ v.support, c i • b i, ?_⟩
    change (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)
      (∑ i ∈ v.support, c i • b i) = x
    calc
      _ = ∑ i ∈ v.support, v i • (b.baseChange K) i := by
        simp only [map_sum, map_smul]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hc i, Module.Basis.baseChange_apply]
        simp [Algebra.TensorProduct.includeRight_apply, Algebra.smul_def]
      _ = x := by
        simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
          (b.baseChange K).linearCombination_repr x

/-- For a possibly infinite Galois extension `K/k`, a `K ⊗ A`-valued point of an affine group
fixed by every coefficient automorphism comes from an `A`-valued point. -/
theorem exists_extend_eq_of_isGalois (k K : Type u) [Field k] [Field K] [Algebra k K]
    [IsGalois k K] (A : Type u) [CommRing A] [Algebra k A]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]
    (x : Lie.AffinePoints G (K ⊗[k] A)) (hx : ∀ σ : K ≃ₐ[k] K, conjugate k K A G σ x = x) :
    ∃ y : Lie.AffinePoints G A, extend k K A G y = x := by
  apply CocharacterDatum.exists_affineMap_eq _
    (Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective)
  intro c
  apply (mem_range_includeRight_iff_of_isGalois k K A _).mpr
  intro σ
  have h := congrArg (fun z => (CocharacterDatum.coord z).hom c) (hx σ)
  rw [conjugate, CocharacterDatum.coord_affineMap] at h
  exact h

end Langlands.GroupScheme.TensorGaloisPoint

namespace Langlands.GroupScheme.RelativeRoot

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

/-- A quotient map whose fppf kernel is the range of `d` kills every point of `D`. -/
theorem IsFppfQuotient.comp_comp_eq_one {S : Scheme} {G D C : GroupScheme S} {d : D ⟶ G}
    {q : G ⟶ C} (hq : IsFppfQuotient (SubgroupFunctor.range d) q)
    (hrep : (SubgroupFunctor.range d).IsRepresentedBy d) {T : Over S} (v : T ⟶ D.X) :
    (v ≫ d.hom.hom) ≫ q.hom.hom = 1 := by
  have h := (hq.fibers_iff hrep T 1 (v ≫ d.hom.hom)).2
    (by rw [inv_one, one_mul]; exact SubgroupFunctor.mem_range.2 ⟨v, rfl⟩)
  rw [← h]
  exact MonObj.one_comp _

end Langlands.GroupScheme.RelativeRoot

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Global
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false

universe u

/-- A point with values in an algebraically closed field lifts along a morphism of schemes over
`k` that is surjective and locally of finite type. -/
theorem exists_comp_eq_of_surjective {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    (f : X ⟶ Y) [LocallyOfFiniteType f.left] [Surjective f.left] (Ω : Type u) [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω]
    (v : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Ω)) ⟶ Y) :
    ∃ p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Ω)) ⟶ X, p ≫ f = v := by
  obtain ⟨p, hp⟩ := AlgebraicGeometry.LangWeil.SpaceFamily.exists_lift_of_surjective
    (Ω := Ω) f.left v.left
  refine ⟨Over.homMk p ?_, Over.OverMorphism.ext hp⟩
  rw [← Over.w f, ← Category.assoc, hp, Over.w v]

/-- A rational point has the same image over the geometric adeles whether it is first viewed
over `F̄` or over the adeles. -/
theorem geometricDiagonal_ofId_eq_extend_rational {F : Type} [Field F] [NumberField F]
    (H : GroupScheme (Spec (CommRingCat.of F))) (c : RationalGroupPoints F H) :
    geometricDiagonal F H (Lie.affineMap H (Algebra.ofId F (AlgebraicClosure F)) c) =
      TensorGaloisPoint.extend F (AlgebraicClosure F) (Adeles F) H
        (AdelicGroupPoints.rational F H c) := by
  have h₁ : geometricDiagonal F H =
      Lie.affineMap H (Algebra.TensorProduct.includeLeft :
        AlgebraicClosure F →ₐ[F] AlgebraicClosure F ⊗[F] Adeles F) := rfl
  have h₂ : TensorGaloisPoint.extend F (AlgebraicClosure F) (Adeles F) H =
      Lie.affineMap H (Algebra.TensorProduct.includeRight :
        Adeles F →ₐ[F] AlgebraicClosure F ⊗[F] Adeles F) := rfl
  have h₃ : AdelicGroupPoints.rational F H = Lie.affineMap H (Algebra.ofId F (Adeles F)) := rfl
  rw [h₁, h₂, h₃, ← Lie.affineMap_comp, ← Lie.affineMap_comp,
    Subsingleton.elim ((Algebra.TensorProduct.includeLeft :
        AlgebraicClosure F →ₐ[F] AlgebraicClosure F ⊗[F] Adeles F).comp
      (Algebra.ofId F (AlgebraicClosure F)))
      ((Algebra.TensorProduct.includeRight :
        Adeles F →ₐ[F] AlgebraicClosure F ⊗[F] Adeles F).comp (Algebra.ofId F (Adeles F)))]

namespace RegularDatum

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (r : RegularDatum F G)

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)

omit [NumberField F] in
/-- Changing the coefficient algebra commutes with a homomorphism of group schemes. -/
theorem affineMap_comp_groupHom {H H' : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ H')
    {R S : Type} [CommRing R] [Algebra F R] [CommRing S] [Algebra F S] (φ : R →ₐ[F] S)
    (x : Lie.AffinePoints H R) :
    Lie.affineMap H' φ (x ≫ f.hom.hom) = Lie.affineMap H φ x ≫ f.hom.hom := by
  simp only [Lie.affineMap_apply, Category.assoc]

omit [NumberField F] in
/-- Over `F̄`, every point of the cocenter is the image of a point of the maximal torus under
`ψ` followed by the quotient map. -/
theorem exists_torus_comp_eq (hr : r.IsRegularElliptic)
    {C : GroupScheme (Spec (CommRingCat.of F))} {q : G ⟶ C}
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range r.d) q)
    (y : Lie.AffinePoints C K) :
    ∃ w : Lie.AffinePoints r.a.torus.toGrp K,
      r.ψ.toFun (𝟙 _) (w ≫ r.a.inclusion.hom.hom) ≫ q.hom.hom = y := by
  have hG := hr.2.1
  have hd := hr.2.2.2.1
  have hrep : (SubgroupFunctor.range r.d).IsRepresentedBy r.d := hd.2 ▸ hd.isRepresentedBy
  have : LocallyOfFinitePresentation q.hom.hom.left := hq.2.2.1
  have : Surjective q.hom.hom.left := hq.2.1
  obtain ⟨p, hp⟩ := exists_comp_eq_of_surjective q.hom.hom K y
  have hG₀ : IsConnectedReductive r.G₀ := r.a.isCover.isConnectedReductive
  have : Surjective (subgroupProductMap r.a.derivedInclusion r.a.inclusion).left :=
    derivedMaximalTorusProductSurjectivity F r.G₀ r.a.derived r.a.torus r.a.derivedInclusion
      r.a.inclusion hG₀ r.a.isCover.isDerivedSubgroup r.a.isMaximal
  have : LocallyOfFiniteType (subgroupProductMap r.a.derivedInclusion r.a.inclusion).left := by
    have : Smooth r.a.derived.X.hom := hr.2.2.1.isSemisimple.isConnectedReductive.smooth
    have : Smooth r.a.torus.toGrp.X.hom := r.a.isMaximal.1.smooth
    have : LocallyOfFiniteType
        ((subgroupProductMap r.a.derivedInclusion r.a.inclusion).left ≫ r.G₀.X.hom) := by
      rw [Over.w, Over.tensorObj_hom]
      infer_instance
    exact locallyOfFiniteType_of_comp _ r.G₀.X.hom
  obtain ⟨x, hx⟩ := exists_comp_eq_of_surjective
    (subgroupProductMap r.a.derivedInclusion r.a.inclusion) K ((r.ψ.toFun (𝟙 _)).symm p)
  obtain ⟨v, hv⟩ := (r.exists_derived_iff hG hd (𝟙 _)
    ((x ≫ CartesianMonoidalCategory.fst _ _) ≫ r.a.derivedInclusion.hom.hom)).1
      ⟨x ≫ CartesianMonoidalCategory.fst _ _, rfl⟩
  have hx' : x ≫ subgroupProductMap r.a.derivedInclusion r.a.inclusion =
      (x ≫ CartesianMonoidalCategory.fst _ _) ≫ r.a.derivedInclusion.hom.hom *
        (x ≫ CartesianMonoidalCategory.snd _ _) ≫ r.a.inclusion.hom.hom := by
    rw [subgroupProductMap, MonObj.comp_mul, Category.assoc, Category.assoc]
  refine ⟨x ≫ CartesianMonoidalCategory.snd _ _, ?_⟩
  rw [← hp, ← MulEquiv.apply_symm_apply (r.ψ.toFun (𝟙 _)) p, ← hx, hx', map_mul, ← hv,
    MonObj.mul_comp, RelativeRoot.IsFppfQuotient.comp_comp_eq_one hq hrep, one_mul]

/-- If the Galois coboundary of `t` comes from the simply connected torus, then the image of
`ψ(t)` in the cocenter is fixed by Galois. -/
theorem conjugate_cocenter_torusImage (hr : r.IsRegularElliptic)
    {C : GroupScheme (Spec (CommRingCat.of F))} {q : G ⟶ C}
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range r.d) q)
    (t : OverAdeles F r.a.torus.toGrp)
    (ht : ∀ σ : Γ, ∃ e, GroupScheme.affinePointsTarget r.a.scTorus.toGrp
        (CommGroupScheme.groupHom r.a.scToTorus) (CommAlgCat.of F B) e =
      t * (TensorGaloisPoint.conjugate F K (Adeles F) r.a.torus.toGrp σ t)⁻¹) (σ : Γ) :
    TensorGaloisPoint.conjugate F K (Adeles F) C σ
      (G.affinePointsTarget q (CommAlgCat.of F B) (r.torusImage t)) =
      G.affinePointsTarget q (CommAlgCat.of F B) (r.torusImage t) := by
  have hG := hr.2.1
  have hd := hr.2.2.2.1
  have hrep : (SubgroupFunctor.range r.d).IsRepresentedBy r.d := hd.2 ▸ hd.isRepresentedBy
  have hkill : ∀ v : OverAdeles F r.D,
      G.affinePointsTarget q (CommAlgCat.of F B) (r.derivedImage v) = 1 := fun v =>
    RelativeRoot.IsFppfQuotient.comp_comp_eq_one hq hrep v
  obtain ⟨h, hh⟩ := hr.2.2.2.2.2.2.2 σ
  obtain ⟨e, he⟩ := ht σ
  have hσt : TensorGaloisPoint.conjugate F K (Adeles F) r.a.torus.toGrp σ t =
      (GroupScheme.affinePointsTarget r.a.scTorus.toGrp (CommGroupScheme.groupHom r.a.scToTorus)
        (CommAlgCat.of F B) e)⁻¹ * t := by
    rw [he]
    group
  obtain ⟨v, hv⟩ := r.exists_derived_of_scTorus hG hd (adelicStructure F) e
  have htr : r.torusImage (GroupScheme.affinePointsTarget r.a.scTorus.toGrp
      (CommGroupScheme.groupHom r.a.scToTorus) (CommAlgCat.of F B) e) = r.derivedImage v := by
    rw [← transport_eq_torusImage, transport_apply]
    exact hv.symm
  rw [conjugate_affinePointsTarget, r.conjugate_torusImage hG hh, hσt]
  simp only [map_mul, map_inv, htr, hkill, one_mul, inv_one, mul_one]

omit [NumberField F] in
/-- If `ψ(w)` maps to a Galois-fixed point of the cocenter over `F̄`, then the Galois
coboundary of `w` comes from the simply connected torus. -/
theorem exists_scTorus_coboundary (hr : r.IsRegularElliptic)
    {C : GroupScheme (Spec (CommRingCat.of F))} {q : G ⟶ C}
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range r.d) q)
    (w : Lie.AffinePoints r.a.torus.toGrp K) {y : Lie.AffinePoints C K}
    (hy : ∀ σ : Γ, Lie.affineMap C σ.toAlgHom y = y)
    (hw : r.ψ.toFun (𝟙 _) (w ≫ r.a.inclusion.hom.hom) ≫ q.hom.hom = y) (σ : Γ) :
    ∃ s : Lie.AffinePoints r.a.scTorus.toGrp K,
      GroupScheme.affinePointsTarget r.a.scTorus.toGrp (CommGroupScheme.groupHom r.a.scToTorus)
        (CommAlgCat.of F K) s = w * (Lie.affineMap r.a.torus.toGrp σ.toAlgHom w)⁻¹ := by
  have hG := hr.2.1
  have hd := hr.2.2.2.1
  have hrep : (SubgroupFunctor.range r.d).IsRepresentedBy r.d := hd.2 ▸ hd.isRepresentedBy
  obtain ⟨h, hh⟩ := hr.2.2.2.2.2.2.2 σ
  have hu : r.D.affinePointsTarget r.d (CommAlgCat.of F K) h ≫ q.hom.hom = 1 := by
    rw [affinePointsTarget_apply]
    exact RelativeRoot.IsFppfQuotient.comp_comp_eq_one hq hrep h
  have hi : Lie.affineMap r.a.torus.toGrp σ.toAlgHom w ≫ r.a.inclusion.hom.hom =
      Lie.affineMap r.G₀ σ.toAlgHom (w ≫ r.a.inclusion.hom.hom) :=
    (affineMap_comp_groupHom r.a.inclusion σ.toAlgHom w).symm
  have hq1 : r.ψ.toFun (𝟙 _) (Lie.affineMap r.a.torus.toGrp σ.toAlgHom w ≫
        r.a.inclusion.hom.hom) ≫ q.hom.hom =
      r.ψ.toFun (𝟙 _) (w ≫ r.a.inclusion.hom.hom) ≫ q.hom.hom := by
    have e2 : Lie.affineMap G σ.toAlgHom (r.ψ.toFun (𝟙 _) (w ≫ r.a.inclusion.hom.hom)) ≫
          q.hom.hom =
        r.ψ.toFun (𝟙 _) (Lie.affineMap r.a.torus.toGrp σ.toAlgHom w ≫
          r.a.inclusion.hom.hom) ≫ q.hom.hom := by
      rw [hh (w ≫ r.a.inclusion.hom.hom), MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
        hu, one_mul, inv_one, mul_one, ← hi]
    rw [← e2, ← affineMap_comp_groupHom, hw, hy]
  obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.1 ((hq.fibers_iff hrep _ _ _).1 hq1)
  have hv' : v ≫ r.d.hom.hom = r.ψ.toFun (𝟙 _)
      (((Lie.affineMap r.a.torus.toGrp σ.toAlgHom w)⁻¹ * w) ≫ r.a.inclusion.hom.hom) := by
    rw [hv, MonObj.mul_comp, GrpObj.inv_comp, map_mul, map_inv]
  obtain ⟨s, hs⟩ := r.exists_scTorus hr.2.2.1 hG hd (𝟙 _) _ v hv'
  refine ⟨s, ?_⟩
  rw [affinePointsTarget_apply]
  exact hs.trans (mul_comm _ _)

/-- The image of a point `w` of the maximal torus over `F̄` in the cocenter over the geometric
adeles is the image of `q(ψ(w))`. -/
theorem affinePointsTarget_torusImage_geometricDiagonal
    {C : GroupScheme (Spec (CommRingCat.of F))} (q : G ⟶ C)
    (w : Lie.AffinePoints r.a.torus.toGrp K) :
    G.affinePointsTarget q (CommAlgCat.of F B)
        (r.torusImage (geometricDiagonal F r.a.torus.toGrp w)) =
      geometricDiagonal F C (r.ψ.toFun (𝟙 _) (w ≫ r.a.inclusion.hom.hom) ≫ q.hom.hom) := by
  have e1 : geometricDiagonal F r.a.torus.toGrp w ≫ r.a.inclusion.hom.hom =
      geometricDiagonal F r.G₀ (w ≫ r.a.inclusion.hom.hom) := by
    rw [geometricDiagonal_apply, geometricDiagonal_apply, Category.assoc]
  rw [torusImage_apply, e1, adelicIso_geometricDiagonal, affinePointsTarget_apply,
    geometricDiagonal_apply, geometricDiagonal_apply, Category.assoc]

/-- If `ψ(w)` maps to the inverse of the rational factor `c` and the cocenter image of `ψ(t)`
is `c · q(k)`, then `ψ(w t) g` and `k` have the same image in the cocenter. -/
theorem comp_cocenter_eq (hr : r.IsRegularElliptic)
    {C : GroupScheme (Spec (CommRingCat.of F))} {q : G ⟶ C}
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range r.d) q)
    (t : OverAdeles F r.a.torus.toGrp) (g : OverAdeles F r.D)
    (w : Lie.AffinePoints r.a.torus.toGrp K) (c : RationalGroupPoints F C)
    (k : AdelicGroupPoints F G)
    (hw : r.ψ.toFun (𝟙 _) (w ≫ r.a.inclusion.hom.hom) ≫ q.hom.hom =
      (Lie.affineMap C (Algebra.ofId F K) c)⁻¹)
    (hk : G.affinePointsTarget q (CommAlgCat.of F B) (r.torusImage t) =
      TensorGaloisPoint.extend F K (Adeles F) C
        (AdelicGroupPoints.rational F C c * AdelicGroupPoints.map F G C q k)) :
    G.affinePointsTarget q (CommAlgCat.of F B)
        (r.torusImage (geometricDiagonal F r.a.torus.toGrp w * t) * r.derivedImage g) =
      G.affinePointsTarget q (CommAlgCat.of F B)
        (TensorGaloisPoint.extend F K (Adeles F) G k) := by
  have hd := hr.2.2.2.1
  have hrep : (SubgroupFunctor.range r.d).IsRepresentedBy r.d := hd.2 ▸ hd.isRepresentedBy
  have hkill : ∀ v : OverAdeles F r.D,
      G.affinePointsTarget q (CommAlgCat.of F B) (r.derivedImage v) = 1 := fun v =>
    RelativeRoot.IsFppfQuotient.comp_comp_eq_one hq hrep v
  -- The two images of the rational factor over the geometric adeles agree.
  have hdiag : geometricDiagonal F C (Lie.affineMap C (Algebra.ofId F K) c) =
      TensorGaloisPoint.extend F K (Adeles F) C (AdelicGroupPoints.rational F C c) :=
    geometricDiagonal_ofId_eq_extend_rational C c
  have hext : TensorGaloisPoint.extend F K (Adeles F) C
      (AdelicGroupPoints.map F G C q k) =
      G.affinePointsTarget q (CommAlgCat.of F B) (TensorGaloisPoint.extend F K (Adeles F) G k) := by
    rw [AdelicGroupPoints.map_apply, affinePointsTarget_apply, affinePointsTarget_apply]
    exact affineMap_comp_groupHom q (Algebra.TensorProduct.includeRight : Adeles F →ₐ[F] B) k
  have htdiag : G.affinePointsTarget q (CommAlgCat.of F B)
      (r.torusImage (geometricDiagonal F r.a.torus.toGrp w)) =
      geometricDiagonal F C (Lie.affineMap C (Algebra.ofId F K) c)⁻¹ := by
    rw [r.affinePointsTarget_torusImage_geometricDiagonal q w, hw]
  rw [map_mul, map_mul, map_mul, hkill, mul_one, htdiag, hk, map_mul, hext, ← hdiag, map_inv,
    inv_mul_cancel_left]

/-- The final step of cocenter approximation: if `ψ(w)` maps to the inverse of the rational
factor `c` and the cocenter image of `ψ(t)` is `c · q(k)`, then `ψ(w t) g` lies in
`ψ(D(Ā)) k`. -/
theorem exists_derived_mul_extend (hr : r.IsRegularElliptic)
    {C : GroupScheme (Spec (CommRingCat.of F))} {q : G ⟶ C}
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range r.d) q)
    (t : OverAdeles F r.a.torus.toGrp) (g : OverAdeles F r.D)
    (w : Lie.AffinePoints r.a.torus.toGrp K) (c : RationalGroupPoints F C)
    (k : AdelicGroupPoints F G)
    (hw : r.ψ.toFun (𝟙 _) (w ≫ r.a.inclusion.hom.hom) ≫ q.hom.hom =
      (Lie.affineMap C (Algebra.ofId F K) c)⁻¹)
    (hk : G.affinePointsTarget q (CommAlgCat.of F B) (r.torusImage t) =
      TensorGaloisPoint.extend F K (Adeles F) C
        (AdelicGroupPoints.rational F C c * AdelicGroupPoints.map F G C q k)) :
    ∃ u : OverAdeles F r.D,
      r.torusImage (geometricDiagonal F r.a.torus.toGrp w * t) * r.derivedImage g =
        r.derivedImage u * TensorGaloisPoint.extend F K (Adeles F) G k := by
  have hd := hr.2.2.2.1
  have hrep : (SubgroupFunctor.range r.d).IsRepresentedBy r.d := hd.2 ▸ hd.isRepresentedBy
  have hkey := r.comp_cocenter_eq hr hq t g w c k hw hk
  rw [affinePointsTarget_apply, affinePointsTarget_apply] at hkey
  have hmem := (hq.fibers_iff hrep _
    (r.torusImage (geometricDiagonal F r.a.torus.toGrp w * t) * r.derivedImage g)⁻¹
    (TensorGaloisPoint.extend F K (Adeles F) G k)⁻¹).1 (by
      rw [GrpObj.inv_comp, GrpObj.inv_comp, hkey])
  obtain ⟨u, hu⟩ := SubgroupFunctor.mem_range.1 hmem
  rw [inv_inv] at hu
  refine ⟨u, ?_⟩
  change _ = u ≫ r.d.hom.hom * _
  rw [hu, inv_mul_cancel_right]

/-- Cocenter approximation for the centralizer torus, in the coordinates of the regular datum,
from the adelic factorization `C(𝔸) = C(F) · q(G(𝔸))` of the cocenter. -/
theorem exists_cocenterApproximation (hACF : AdelicCocenterFactorizationStatement)
    (hr : r.IsRegularElliptic) (t : OverAdeles F r.a.torus.toGrp)
    (ht : ∀ σ : Γ, ∃ e, GroupScheme.affinePointsTarget r.a.scTorus.toGrp
        (CommGroupScheme.groupHom r.a.scToTorus) (CommAlgCat.of F B) e =
      t * (TensorGaloisPoint.conjugate F K (Adeles F) r.a.torus.toGrp σ t)⁻¹)
    (g : OverAdeles F r.D) :
    ∃ (w : Lie.AffinePoints r.a.torus.toGrp K) (ε : Γ → Lie.AffinePoints r.a.scTorus.toGrp K)
      (u : OverAdeles F r.D) (k : AdelicGroupPoints F G),
      (∀ σ, GroupScheme.affinePointsTarget r.a.scTorus.toGrp (CommGroupScheme.groupHom r.a.scToTorus)
          (CommAlgCat.of F K) (ε σ) = w * (Lie.affineMap r.a.torus.toGrp σ.toAlgHom w)⁻¹) ∧
      r.torusImage (geometricDiagonal F r.a.torus.toGrp w * t) * r.derivedImage g =
        r.derivedImage u * TensorGaloisPoint.extend F K (Adeles F) G k := by
  have hG := hr.2.1
  have hd := hr.2.2.2.1
  have hrep : (SubgroupFunctor.range r.d).IsRepresentedBy r.d := hd.2 ▸ hd.isRepresentedBy
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨C, q, hCa, hq, hC, -⟩ := cocenterQuotientExistence F G r.D r.d hG hd
  have : IsAffine C.toGrp.X.left := hCa
  -- The cocenter image of `ψ(t)` is Galois invariant.
  have hfix := r.conjugate_cocenter_torusImage hr hq t ht
  -- Descend it to the adeles and factor it.
  obtain ⟨x₀, hx₀⟩ := TensorGaloisPoint.exists_extend_eq_of_isGalois F K (Adeles F) C.toGrp
    (G.affinePointsTarget q (CommAlgCat.of F B) (r.torusImage t)) hfix
  obtain ⟨k, hk⟩ := hACF F G r.D r.d hG hd hr.2.2.2.2.1 C.toGrp q hC hq x₀
  obtain ⟨c, hc⟩ := MonoidHom.mem_range.1 hk
  have hx₀' : x₀ = AdelicGroupPoints.rational F C.toGrp c *
      AdelicGroupPoints.map F G C.toGrp q k := by
    rw [hc, inv_mul_cancel_right]
  -- Lift the inverse of the rational factor to the maximal torus over `F̄`.
  obtain ⟨w, hw⟩ := r.exists_torus_comp_eq hr hq (Lie.affineMap C.toGrp (Algebra.ofId F K) c)⁻¹
  have hrat : ∀ σ : Γ, Lie.affineMap C.toGrp σ.toAlgHom
      (Lie.affineMap C.toGrp (Algebra.ofId F K) c) = Lie.affineMap C.toGrp (Algebra.ofId F K) c := by
    intro σ
    rw [← Lie.affineMap_comp, Subsingleton.elim (σ.toAlgHom.comp (Algebra.ofId F K))
      (Algebra.ofId F K)]
  -- Its Galois coboundary lies in the simply connected torus.
  have hε := r.exists_scTorus_coboundary hr hq w
    (fun σ => by rw [map_inv, hrat]) hw
  choose ε hε using hε
  obtain ⟨u, hu⟩ := r.exists_derived_mul_extend hr hq t g w c k hw (by rw [← hx₀, hx₀'])
  exact ⟨w, ε, u, k, hε, hu⟩

end RegularDatum

/-- `CocenterApproximationStatement` follows from `AdelicCocenterFactorizationStatement`. -/
theorem cocenterApproximation_of_adelicCocenterFactorization
    (hACF : AdelicCocenterFactorizationStatement) : CocenterApproximationStatement := by
  intro F _ _ G r hr incl torusImage ιB ιK t ht g
  exact r.exists_cocenterApproximation hACF hr t ht g

end Langlands.Stabilization.Elliptic
