import Langlands.Endoscopy.Cover.GeometricPreimage
import Langlands.Endoscopy.Cover.TorusConjugationProof
import Langlands.GroupScheme.SemidirectProduct
import Langlands.GroupScheme.CentralSurjectionImage.PreimageCommutative
import Langlands.GroupScheme.Torus.CentralExtensionProof
import Langlands.GroupScheme.SimplyConnected.DerivedCoverTorusProductSmoothProof

/-! # The geometric preimage in the semidirect product -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj
open GroupScheme GroupScheme.AlgebraicFundamentalGroup

universe u

namespace GeometricPreimage

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {a : Choice k G} {A : AutomorphicAction a.torus.toGrp a.cover}
  (h : IsGeometricConjugation a A)

/-- The given action in semidirect product coordinates. -/
abbrev action (B : AutomorphicAction a.torus.toGrp a.cover) :
    Semidirect.AutAction a.torus.X a.cover.X :=
  ⟨B.hom,B.one_left,B.mul_left,B.mul_right⟩

abbrev total (B : AutomorphicAction a.torus.toGrp a.cover) : GroupScheme (Spec (CommRingCat.of k)) :=
  Grp.mk (action B).obj

def mult (B : AutomorphicAction a.torus.toGrp a.cover) : (total B).X ⟶ G.X :=
  ((action B).left ≫ (a.covering ≫ a.derivedInclusion).hom.hom) *
    ((action B).right ≫ a.inclusion.hom.hom)

include h in
theorem mult_hom : IsMonHom (mult A) := by
  apply Semidirect.isMonHom_of_mul_comp
  intro X x z
  simp only [mult,MonObj.comp_mul,← Category.assoc,Semidirect.AutAction.mul_left,
    Semidirect.AutAction.mul_right]
  rw [MonObj.mul_comp,MonObj.mul_comp]
  have hc := (h (X := X)).1 (x ≫ (action A).right) (z ≫ (action A).left)
  rw [AutomorphicAction.act_eq] at hc
  rw [hc]
  group

/-- The central projection in product coordinates. -/
def projection (ha : IsGeometricConjugation a A) : total A ⟶ G :=
  letI := mult_hom ha
  Grp.homMk (mult A)

def diag (B : AutomorphicAction a.torus.toGrp a.cover) : a.scTorus.X ⟶ (total B).X :=
  (action B).pt a.scInclusion.hom.hom⁻¹ (CommGroupScheme.groupHom a.scToTorus).hom.hom

theorem diag_left {X : _root_.CategoryTheory.Over (Spec (CommRingCat.of k))} (u : X ⟶ a.scTorus.X) :
    (u ≫ diag A) ≫ (action A).left = (u ≫ a.scInclusion.hom.hom)⁻¹ := by
  rw [Category.assoc,diag,Semidirect.AutAction.pt_left,GrpObj.comp_inv]

theorem diag_right {X : _root_.CategoryTheory.Over (Spec (CommRingCat.of k))} (u : X ⟶ a.scTorus.X) :
    (u ≫ diag A) ≫ (action A).right = u ≫ (CommGroupScheme.groupHom a.scToTorus).hom.hom := by
  rw [Category.assoc,diag,Semidirect.AutAction.pt_right]

include h in
theorem diag_hom : IsMonHom (diag A) := by
  apply Semidirect.isMonHom_of_mul_comp
  intro X u v
  apply (action A).hom_ext
  · rw [Semidirect.AutAction.mul_left,diag_left,diag_left,diag_left,diag_right]
    have h₀ := (h (X := X)).2.2 u (v ≫ a.scInclusion.hom.hom)⁻¹
    rw [AutomorphicAction.act_eq] at h₀
    rw [h₀,MonObj.mul_comp]
    group
  · rw [Semidirect.AutAction.mul_right,diag_right,diag_right,diag_right,MonObj.mul_comp]

def diagonal (ha : IsGeometricConjugation a A) : a.scTorus.toGrp ⟶ total A :=
  letI := diag_hom ha
  Grp.homMk (diag A)

include h in
theorem central : IsCentral (diagonal h) := by
  intro X u V f x
  change (f ≫ (u ≫ diag A)) * x = x * (f ≫ (u ≫ diag A))
  rw [← Category.assoc]
  apply (action A).hom_ext
  · rw [Semidirect.AutAction.mul_left,Semidirect.AutAction.mul_left,diag_left,diag_right]
    have h₁ := (h (X := V)).2.2 (f ≫ u) (x ≫ (action A).left)
    have h₂ := (h (X := V)).2.1 (x ≫ (action A).right) (f ≫ u)⁻¹
    rw [AutomorphicAction.act_eq] at h₁
    rw [AutomorphicAction.act_eq,GrpObj.inv_comp] at h₂
    rw [h₁,h₂]
    group
  · rw [Semidirect.AutAction.mul_right,Semidirect.AutAction.mul_right,mul_comm]

include h

theorem diagonal_projection : (diagonal h).hom.hom ≫ (projection h).hom.hom = 1 := by
  have hw := (subgroupIntersection_isPullback (a.covering ≫ a.derivedInclusion) a.inclusion).w
  change a.scInclusion.hom.hom ≫ (a.covering ≫ a.derivedInclusion).hom.hom =
    (CommGroupScheme.groupHom a.scToTorus).hom.hom ≫ a.inclusion.hom.hom at hw
  change diag A ≫ mult A = _
  rw [mult,MonObj.comp_mul,← Category.assoc,← Category.assoc,diag,
    Semidirect.AutAction.pt_left,Semidirect.AutAction.pt_right,GrpObj.inv_comp,hw,inv_mul_cancel]

theorem lift_kernel {X : _root_.CategoryTheory.Over (Spec (CommRingCat.of k))}
    (x : X ⟶ (total A).X) (hx : x ≫ (projection h).hom.hom = 1) :
    ∃ u : X ⟶ a.scTorus.X, u ≫ (diagonal h).hom.hom = x := by
  change x ≫ mult A = 1 at hx
  rw [mult,MonObj.comp_mul,← Category.assoc,← Category.assoc] at hx
  have he : (x ≫ (action A).left)⁻¹ ≫ (a.covering ≫ a.derivedInclusion).hom.hom =
      (x ≫ (action A).right) ≫ a.inclusion.hom.hom := by
    rw [GrpObj.inv_comp,eq_inv_of_mul_eq_one_right hx]
  have P := subgroupIntersection_isPullback (a.covering ≫ a.derivedInclusion) a.inclusion
  let u : X ⟶ a.scTorus.X := P.lift _ _ he
  have hl : u ≫ a.scInclusion.hom.hom = (x ≫ (action A).left)⁻¹ := P.lift_fst _ _ he
  have hr : u ≫ (CommGroupScheme.groupHom a.scToTorus).hom.hom = x ≫ (action A).right :=
    P.lift_snd _ _ he
  refine ⟨u, (action A).hom_ext ?_ ?_⟩
  · change (u ≫ diag A) ≫ (action A).left = _
    rw [diag_left,hl,inv_inv]
  · exact (diag_right (A := A) u).trans hr

theorem closed : IsClosedSubgroup (diagonal h) := by
  have := a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  have := a.isMaximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffineHom (total A).X.hom := SecondCenter.isAffineHom_tensor a.cover.X a.torus.X
  let f := (action A).left⁻¹
  have : IsAffineHom (f.left ≫ a.cover.X.hom) := by rwa [Over.w f]
  have : IsAffineHom f.left := IsAffineHom.of_comp _ a.cover.X.hom
  have hf : (diagonal h).hom.hom ≫ f = a.scInclusion.hom.hom := by
    change diag A ≫ (action A).left⁻¹ = _
    rw [GrpObj.comp_inv,diag,Semidirect.AutAction.pt_left,inv_inv]
  have : IsClosedImmersion ((diagonal h).hom.hom.left ≫ f.left) := by
    rw [← Over.comp_left,hf]
    exact isClosedSubgroup_subgroupIntersectionFst _ a.isMaximal.2.1
  exact IsClosedImmersion.of_comp (diagonal h).hom.hom.left f.left

open CentralSurjectionImage

variable (b : Choice k G)

/-- The diagonal lifts through the preimage, since its projection is trivial. -/
theorem lift_diagonal :
    ∃ z : a.scTorus.toGrp ⟶ preimage (projection h) b.inclusion,
      z ≫ preι (projection h) b.inclusion = diagonal h ∧
      z.hom.hom ≫ (preπ (projection h) b.inclusion).hom.hom = 1 := by
  have : Mono b.inclusion.hom.hom := b.isMaximal.2.1.mono_overHom
  have P := preimage_isPullback (projection h) b.inclusion
  have he : (diagonal h).hom.hom ≫ (projection h).hom.hom =
      (1 : a.scTorus.X ⟶ b.torus.X) ≫ b.inclusion.hom.hom := by
    rw [diagonal_projection,MonObj.one_comp]
  let f := P.lift _ _ he
  have hf : f ≫ (preι (projection h) b.inclusion).hom.hom = (diagonal h).hom.hom := P.lift_fst _ _ he
  have : IsMonHom f := by
    apply Semidirect.isMonHom_of_mul_comp
    intro X x y
    apply (cancel_mono (preι (projection h) b.inclusion).hom.hom).mp
    rw [MonObj.mul_comp (x ≫ f) (y ≫ f) (preι (projection h) b.inclusion).hom.hom,
      Category.assoc,Category.assoc,Category.assoc,hf,MonObj.mul_comp]
  refine ⟨Grp.homMk f,?_,P.lift_snd _ _ he⟩
  exact Grp.hom_ext _ _ hf

variable (z : a.scTorus.toGrp ⟶ preimage (projection h) b.inclusion)
  (hz : z ≫ preι (projection h) b.inclusion = diagonal h)
  (hp : z.hom.hom ≫ (preπ (projection h) b.inclusion).hom.hom = 1)

include hz hp

theorem kernel_eq : SubgroupFunctor.range (kernelι (preπ (projection h) b.inclusion)) =
    SubgroupFunctor.range z := by
  have : Mono b.inclusion.hom.hom := b.isMaximal.2.1.mono_overHom
  apply le_antisymm
  · intro X x hx
    have hx' := (mem_range_kernelι_iff _ _).mp hx
    have hq : (x ≫ (preι (projection h) b.inclusion).hom.hom) ≫ (projection h).hom.hom = 1 := by
      rw [Category.assoc,(preimage_isPullback (projection h) b.inclusion).w,
        ← Category.assoc,hx',MonObj.one_comp]
    obtain ⟨u,hu⟩ := lift_kernel h _ hq
    apply SubgroupFunctor.mem_range.mpr
    refine ⟨u,?_⟩
    apply (cancel_mono (preι (projection h) b.inclusion).hom.hom).mp
    rw [Category.assoc,← Grp.comp_hom_hom,hz,hu]
  · intro X x hx
    obtain ⟨u,rfl⟩ := SubgroupFunctor.mem_range.mp hx
    apply (mem_range_kernelι_iff _ _).mpr
    rw [Category.assoc,hp,MonObj.comp_one]

/-- The auxiliary group is a central extension of the second torus by the
preimage torus of the first. -/
theorem isTorus : IsTorus (preimage (projection h) b.inclusion) := by
  have : IsClosedImmersion b.inclusion.hom.hom.left := b.isMaximal.2.1
  have hs : IsClosedSubgroup (preι (projection h) b.inclusion) :=
    preι_isClosedImmersion _ _
  have hz₁ : IsClosedSubgroup z := IsClosedSubgroup.of_comp hs (hz.symm ▸ closed h)
  have hz₂ : IsCentral z := IsCentral.of_comp hs.mono_overHom (hz.symm ▸ central h)
  apply centralTorusExtensionStatement k _ a.scTorus z a.scPreimage_isTorus hz₁ hz₂ b.torus
    (preπ (projection h) b.inclusion) b.isMaximal.1
  · have := a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
    have := a.isMaximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom
    have := a.isCover.isConnectedReductive.isAffineHom
    have : IsAffineHom (total A).X.hom := SecondCenter.isAffineHom_tensor a.cover.X a.torus.X
    have : IsAffineHom ((projection h).hom.hom.left ≫ G.X.hom) := by rwa [Over.w]
    have : IsAffineHom (projection h).hom.hom.left := IsAffineHom.of_comp _ G.X.hom
    exact MorphismProperty.of_isPullback (P := @IsAffineHom)
      (preimage_isPullback_scheme (projection h) b.inclusion) inferInstance
  · have : Smooth (projection h).hom.hom.left :=
      derivedCoverTorusProductSmooth k G a.derived a.cover a.torus
        a.derivedInclusion a.covering a.inclusion a.isCover a.isMaximal
    have : Surjective (projection h).hom.hom.left :=
      surjective_subgroupProductMap_of_surjective_first a.covering a.derivedInclusion
        a.inclusion a.isCover.isSimplyConnectedCover.isCentralIsogeny.surjective
        (derivedMaximalTorusProductSurjectivity k G a.derived a.torus a.derivedInclusion a.inclusion
          a.isCover.isConnectedReductive a.isCover.isDerivedSubgroup a.isMaximal)
    exact ⟨preπ_flat _ _, preπ_surjective _ _, preπ_locallyOfFinitePresentation _ _,
      kernel_eq h b z hz hp⟩

/-- Record the two projections and the twisted product law on the preimage. -/
theorem exists_data : ∃ R : CommGroupScheme (Spec (CommRingCat.of k)),
    IsTorus R.toGrp ∧ Nonempty (GeometricPreimage a A b R) := by
  have hR := isTorus h b z hz hp
  let R : CommGroupScheme (Spec (CommRingCat.of k)) :=
    { preimage (projection h) b.inclusion with comm := hR.isCommMonObj }
  let s : R.toGrp ⟶ total A := preι (projection h) b.inclusion
  let t : R.toGrp ⟶ a.torus.toGrp := s ≫ Grp.homMk (action A).right
  have hw : z.hom.hom ≫ s.hom.hom = diag A := congrArg (fun m => m.hom.hom) hz
  refine ⟨R,hR,⟨⟨Additive.ofMul z,Additive.ofMul (preπ (projection h) b.inclusion),
    Additive.ofMul t,s.hom.hom ≫ (action A).left,?_,?_,?_,?_,?_⟩⟩⟩
  · have hs : lift (s.hom.hom ≫ (action A).left) t.hom.hom = s.hom.hom :=
      (action A).eta s.hom.hom
    change IsPullback (lift (s.hom.hom ≫ (action A).left) t.hom.hom) _ _ _
    rw [hs]
    exact preimage_isPullback (projection h) b.inclusion
  · change z.hom.hom ≫ s.hom.hom ≫ (action A).left = _
    rw [← Category.assoc,hw,diag,Semidirect.AutAction.pt_left]
  · apply Additive.toMul.injective
    apply Grp.hom_ext
    change z.hom.hom ≫ s.hom.hom ≫ (action A).right = _
    rw [← Category.assoc,hw,diag,Semidirect.AutAction.pt_right]
  · apply Additive.toMul.injective
    exact Grp.hom_ext _ _ hp
  · intro X x y
    rw [← Category.assoc,MonObj.mul_comp,Semidirect.AutAction.mul_left]
    simp only [Category.assoc]
    rfl

end GeometricPreimage

/-- Construct the preimage tori simultaneously for the lifted action. -/
theorem geometricPreimage : GeometricPreimageStatement.{u} := by
  intro k _ G a
  obtain ⟨A,hA⟩ := TorusConjugation.exists_action a
  have h : IsGeometricConjugation a A := hA
  refine ⟨A,h,?_⟩
  intro b
  obtain ⟨z,hz,hp⟩ := GeometricPreimage.lift_diagonal h b
  exact GeometricPreimage.exists_data h b z hz hp

end Langlands.Endoscopy.Cover
