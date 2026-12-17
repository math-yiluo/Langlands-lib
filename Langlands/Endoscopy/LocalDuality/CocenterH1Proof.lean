import Langlands.Endoscopy.LocalDuality.CocenterH1
import Langlands.GroupScheme.CocycleInnerDifference
import Langlands.GroupScheme.CocycleKernelTwist
import Langlands.GroupScheme.InnerTwistQuotient
import Langlands.GroupScheme.Rational.FiniteGaloisTwistExistence
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.Rational.FiniteSeparableQuotientLifts
import Langlands.GroupScheme.GaloisCocycleConstruction
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery
import Langlands.GroupScheme.SimplyConnected.LocalCocycleVanishingProof
import Langlands.GroupScheme.Torus.SplittingAssembly
import Langlands.GroupScheme.CocycleAffineRefinement

/-! # Injectivity of local cohomology under the cocenter projection -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open GroupScheme TwistedConjugacy StableOrbit
open scoped _root_.CategoryTheory.MonObj _root_.Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

namespace CocenterH1

/-- A trivializing cochain of a quotient lifts through a smooth surjection
after refining a finite Galois cover to a larger finite Galois cover. -/
private theorem exists_cochain_lift {F L : Type u} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    {G Q : GroupScheme (Spec (CommRingCat.of F))} (q : G ⟶ Q)
    [Smooth q.hom.hom.left] [Surjective q.hom.hom.left]
    (v : GaloisCocycle.cover F L ⟶ Q.X) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E) (_ : IsGalois F E)
      (r : GaloisCocycle.cover F E ⟶ GaloisCocycle.cover F L) (g : GaloisCocycle.cover F E ⟶ G.X),
      g ≫ q.hom.hom = r ≫ v := by
  let T : Over (Spec (CommRingCat.of L)) := Over.mk (pullback.snd q.hom.hom.left v.left)
  let : Smooth T.hom := inferInstanceAs (Smooth (pullback.snd q.hom.hom.left v.left))
  let : Surjective T.hom := inferInstanceAs (Surjective (pullback.snd q.hom.hom.left v.left))
  let : Nonempty T.left := by
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of L)) := inferInstance
    obtain ⟨z, _⟩ := (inferInstance : Surjective T.hom).surj x
    exact ⟨z⟩
  obtain ⟨M, _, _, hfin, hsep, ⟨w⟩⟩ :=
    Langlands.AlgebraicGeometry.exists_finiteSeparable_point_of_smooth (F := L) T
  let : Algebra F M := ((algebraMap L M).comp (algebraMap F L)).toAlgebra
  let : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional L M := hfin
  let : Algebra.IsSeparable L M := hsep
  let : FiniteDimensional F M := FiniteDimensional.trans F L M
  let : Algebra.IsSeparable F M := Algebra.IsSeparable.trans F L M
  let φ := IsScalarTower.toAlgHom F L M
  let s := ringTestMap F φ
  have hleft : w.left ≫ pullback.snd q.hom.hom.left v.left = s.left := Over.w w
  let g : ringTest F M ⟶ G.X := Over.homMk (w.left ≫ pullback.fst q.hom.hom.left v.left) (by
    rw [Category.assoc, ← Over.w q.hom.hom, pullback.condition_assoc,
      Over.w v, ← Category.assoc, hleft]
    exact Over.w s)
  have hg : g ≫ q.hom.hom = s ≫ v := by
    apply Over.OverMorphism.ext
    change (w.left ≫ pullback.fst q.hom.hom.left v.left) ≫ q.hom.hom.left = s.left ≫ v.left
    rw [Category.assoc, pullback.condition, ← Category.assoc, hleft]
  obtain ⟨E, hfin, hgal, ⟨j⟩⟩ := exists_finite_galois_algHom F M
  let : FiniteDimensional F E := hfin
  let : IsGalois F E := hgal
  let t := ringTestMap F j
  exact ⟨E, inferInstance, inferInstance, hfin, hgal, t ≫ s, t ≫ g,
    by rw [Category.assoc, hg, Category.assoc]⟩

/-- Over a nonarchimedean local field, a finite Galois cover cocycle is trivial
once its image under a smooth surjection with simply connected kernel is trivial. -/
theorem isTrivial_of_map_isTrivial {F L : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    {G Q : GroupScheme (Spec (CommRingCat.of F))} (r : G ⟶ Q)
    [Smooth r.hom.hom.left] [Surjective r.hom.hom.left]
    (hK : GroupScheme.IsSimplyConnected (GroupScheme.kernel r))
    (ξ : Cocycle G (GaloisCocycle.cover F L)) (h : (ξ.map r).IsTrivial) : ξ.IsTrivial := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨E, _, _, _, _, s, g, hg⟩ := exists_cochain_lift r v
  have hquot : ∀ {Z : Over (Spec (CommRingCat.of F))} (a b : Z ⟶ GaloisCocycle.cover F E),
      ((ξ.refine s).map r).toFun a b = (Cocycle.coboundary (g ≫ r.hom.hom)).toFun a b := by
    intro Z a b
    rw [hg]
    simpa only [Cocycle.map, Cocycle.refine_toFun, Cocycle.coboundary, Category.assoc] using
      hv (a ≫ s) (b ≫ s)
  let : IsAffineHom (GroupScheme.kernel r).X.hom := hK.isSemisimple.isConnectedReductive.isAffineHom
  have hk := localSimplyConnectedCocycleVanishing F (GroupScheme.kernel r) hK E
    (Cocycle.kernelTwist (ξ.refine s) r g hquot)
  have h' := Cocycle.isTrivial_of_kernelTwist (ξ.refine s) r g hquot hk
  obtain ⟨hs₁, hs₂, hs₃⟩ := fieldExtension_fpqc F E
  let : Surjective (GaloisCocycle.cover F E).hom := hs₁
  let : Flat (GaloisCocycle.cover F E).hom := hs₂
  let : QuasiCompact (GaloisCocycle.cover F E).hom := hs₃
  exact Cocycle.IsTrivial.of_refine_fpqcCover s h'

/-- A left cocycle takes the value one at the identity. -/
private theorem cocycle_one {Γ A : Type*} [Group Γ] [Group A] [MulDistribMulAction Γ A]
    (z : TwistedConjugacy.Cocycle Γ A) : z.val 1 = 1 := by
  have h := z.property 1 1
  rw [one_mul, one_smul] at h
  exact (mul_eq_left.mp h.symm)

end CocenterH1

open CocenterH1

/-- **Injectivity under the cocenter projection.** Two locally constant classes
with the same image are compared on a common finite Galois cover by twisting
the group through one of them. -/
theorem cocenterH1 : CocenterH1Statement.{u} := by
  intro _ F K _ _ _ _ _ _ _ H D d hG hd hD T hT q hq
  let : IsAffineHom H.X.hom := hG.isAffineHom
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
  have hrep : (SubgroupFunctor.range d).IsRepresentedBy d := hd.2 ▸ hd.isRepresentedBy
  let : QuasiCompact q.hom.hom.left := inferInstance
  let : Smooth q.hom.hom.left :=
    hq.smooth_of_smooth_kernel hrep hD.isSemisimple.isConnectedReductive.smooth
  let : Surjective q.hom.hom.left := hq.2.1
  have hK : GroupScheme.IsSimplyConnected (GroupScheme.kernel q) :=
    GroupScheme.IsSimplyConnected.of_iso (hq.kernelIso hrep).symm hD
  intro x y hxy
  obtain ⟨c, hc, hcx⟩ := x.property
  obtain ⟨c', hc', hcy⟩ := y.property
  -- the relation between the images in the torus
  obtain ⟨t, ht⟩ : ∃ t : GroupScheme.affinePoints T.toGrp (CommAlgCat.of F K), ∀ σ : K ≃ₐ[F] K,
      c'.val σ ≫ q.hom.hom =
        t⁻¹ * (c.val σ ≫ q.hom.hom) * GaloisPoint.conjugate F K T.toGrp σ t := by
    have h := congrArg Subtype.val hxy
    change mapH1 _ _ x.val = mapH1 _ _ y.val at h
    rw [← hcx, ← hcy] at h
    exact Quotient.exact h
  -- a common finite Galois level
  have hopen : {σ : K ≃ₐ[F] K | c.val σ = 1} ∩ {σ | c'.val σ = 1} ∈ 𝓝 1 :=
    Filter.inter_mem ((hc.isOpen_fiber 1).mem_nhds (cocycle_one c))
      ((hc'.isOpen_fiber 1).mem_nhds (cocycle_one c'))
  obtain ⟨E, hE⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp hopen
  have hcE : ∀ σ ∈ E.fixingSubgroup, c.val σ = 1 := fun σ hσ => (hE hσ).1
  have hcE' : ∀ σ ∈ E.fixingSubgroup, c'.val σ = 1 := fun σ hσ => (hE hσ).2
  -- the two cocycles on the finite Galois cover
  let ξ : Cocycle H (GaloisCocycle.cover F E) := GaloisCocycle.ofValues _
    (GaloisCocycleFiniteRecovery.value_mul H c.val c.property E.1 hcE)
  let ζ : Cocycle H (GaloisCocycle.cover F E) := GaloisCocycle.ofValues _
    (GaloisCocycleFiniteRecovery.value_mul H c'.val c'.property E.1 hcE')
  have hξ (σ : K ≃ₐ[F] K) : GaloisPoint.relativeExtend F E K H
      (GaloisCocycle.value ξ (σ.restrictNormal E)) = c.val σ := by
    rw [GaloisCocycle.value_ofValues]
    exact GaloisCocycleFiniteRecovery.extend_value H c.val c.property E.1 hcE σ
  have hζ (σ : K ≃ₐ[F] K) : GaloisPoint.relativeExtend F E K H
      (GaloisCocycle.value ζ (σ.restrictNormal E)) = c'.val σ := by
    rw [GaloisCocycle.value_ofValues]
    exact GaloisCocycleFiniteRecovery.extend_value H c'.val c'.property E.1 hcE' σ
  have hξ' (τ : E ≃ₐ[F] E) : GaloisPoint.relativeExtend F E K H
      (GaloisCocycle.value ξ τ) = c.val (τ.liftNormal K) := by
    simpa only [AlgEquiv.restrict_liftNormal] using hξ (τ.liftNormal K)
  have hζ' (τ : E ≃ₐ[F] E) : GaloisPoint.relativeExtend F E K H
      (GaloisCocycle.value ζ τ) = c'.val (τ.liftNormal K) := by
    simpa only [AlgEquiv.restrict_liftNormal] using hζ (τ.liftNormal K)
  -- the torus element descends to the finite level
  have htfix : t ∈ GaloisPoint.relativeFixedSubgroup F E K T.toGrp := by
    intro τ
    have hτ : τ.restrictScalars F ∈ E.fixingSubgroup :=
      ((E.1.fixingSubgroupEquiv).symm τ).property
    have h := ht (τ.restrictScalars F)
    rw [hcE _ hτ, hcE' _ hτ, MonObj.one_comp, mul_one] at h
    exact (inv_mul_eq_one.mp h.symm).symm
  let t₀ := GaloisPoint.relativeAlgebraicDescend F E K T.toGrp ⟨t, htfix⟩
  have ht₀ : GaloisPoint.relativeExtend F E K T.toGrp t₀ = t :=
    GaloisPoint.relativeExtend_relativeAlgebraicDescend F E K T.toGrp ⟨t, htfix⟩
  have hext (x : H.affinePoints (CommAlgCat.of F E)) :
      GaloisPoint.relativeExtend F E K T.toGrp (x ≫ q.hom.hom) =
        GaloisPoint.relativeExtend F E K H x ≫ q.hom.hom := by
    simp only [GaloisPoint.relativeExtend, affinePointMap_apply, Category.assoc]
  -- the images in the torus are cohomologous on the finite cover
  have hmapval (τ : E ≃ₐ[F] E) : GaloisCocycle.value (ζ.map q) τ =
      GaloisCocycle.value ((ξ.map q).twist t₀) τ := by
    rw [GaloisCocycle.value_twist]
    apply GaloisPoint.relativeExtend_injective F E K T.toGrp
    have e₁ : GaloisCocycle.value (ζ.map q) τ = GaloisCocycle.value ζ τ ≫ q.hom.hom := rfl
    have e₂ : GaloisCocycle.value (ξ.map q) τ = GaloisCocycle.value ξ τ ≫ q.hom.hom := rfl
    rw [e₁, e₂, hext, hζ', ht, map_mul, map_mul, map_inv,
      GaloisPoint.relativeExtend_conjugate_lift, ht₀, hext, hξ']
  have hmap {Z : Over (Spec (CommRingCat.of F))} (a b : Z ⟶ GaloisCocycle.cover F E) :
      (ζ.map q).toFun a b = ((ξ.map q).twist t₀).toFun a b :=
    GaloisCocycle.toFun_eq_of_value_eq _ _ hmapval a b
  -- twist by the second cocycle
  obtain ⟨hs₁, hs₂, hs₃⟩ := fieldExtension_fpqc F E
  let : Surjective (Over.mk (algebraBaseMap F E)).hom := hs₁
  let : Flat (Over.mk (algebraBaseMap F E)).hom := hs₂
  let : QuasiCompact (Over.mk (algebraBaseMap F E)).hom := hs₃
  obtain ⟨H', e, hH', he⟩ := finiteGaloisTwistExistence F E H H hG.isAffineHom
    (AutomorphicAction.conjugation (𝟙 H)) ζ
  let r := e.descendInnerQuotient q ζ he
  obtain ⟨hrsmooth, hrsurj⟩ := e.smooth_surjective_descendInnerQuotient q ζ he
  let : Smooth r.hom.hom.left := hrsmooth
  let : Surjective r.hom.hom.left := hrsurj
  have hKr : GroupScheme.IsSimplyConnected (GroupScheme.kernel r) :=
    e.isSimplyConnected_kernel_descendInnerQuotient q ζ he hK
  let diff := Cocycle.innerDifference ξ ζ e he
  have hdiffq : (diff.map r).IsTrivial := by
    refine ⟨t₀, fun a b => ?_⟩
    change (diff.map r).toFun a b = (a ≫ t₀) * (b ≫ t₀)⁻¹
    rw [Cocycle.map_innerDifference_toFun ξ ζ e he q r (e.comp_descendInnerQuotient q ζ he),
      hmap]
    simp only [Cocycle.twist]
    rw [mul_right_comm ((a ≫ t₀)⁻¹) _ (b ≫ t₀), mul_comm ((a ≫ t₀)⁻¹) (b ≫ t₀)]
    group
  have hdiff : diff.IsTrivial := isTrivial_of_map_isTrivial r hKr diff hdiffq
  obtain ⟨f, hf⟩ := (Cocycle.isTrivial_innerDifference_iff ξ ζ e he).mp hdiff
  have hζξ (τ : E ≃ₐ[F] E) : GaloisCocycle.value ζ τ =
      f⁻¹ * GaloisCocycle.value ξ τ * GaloisPoint.conjugate F E H τ f := by
    rw [← GaloisCocycle.value_twist]
    exact hf (𝟙 _) (GaloisCocycle.arrow F E τ)
  -- extend the twisting point to the separable closure
  apply Subtype.ext
  rw [← hcx, ← hcy]
  apply Quotient.sound
  refine ⟨GaloisPoint.relativeExtend F E K H f, fun σ => ?_⟩
  change c'.val σ = (GaloisPoint.relativeExtend F E K H f)⁻¹ * c.val σ *
    GaloisPoint.conjugate F K H σ (GaloisPoint.relativeExtend F E K H f)
  rw [← hξ σ, ← hζ σ, hζξ, map_mul, map_mul, map_inv, GaloisPoint.relativeExtend_conjugate]

end Langlands.Endoscopy.LocalDuality
