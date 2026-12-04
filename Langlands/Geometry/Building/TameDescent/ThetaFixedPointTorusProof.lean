import Langlands.AlgebraicGeometry.Picard.FieldGroupOpenSubgroupClosedProof
import Langlands.Geometry.Building.TameDescent.ThetaCentralTorusContainment
import Langlands.Geometry.Building.TameDescent.ThetaFixedPointTorusStatement
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.IdentityComponent
import Langlands.GroupScheme.Rational.SplitRankMaximality

/-! # A bounded part of a maximal split torus fixes each fixed building point -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
  AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open MaximalUnramified

private theorem exists_factor_through_fixedPoints
    {B : Scheme.{u}} {Θ : Type u} [Group Θ]
    {H C A : GroupScheme B} {θ : Θ →* Aut H} {c : C ⟶ H}
    (hc : IsFixedPointRepresentation θ c) (i : A ⟶ H)
    (hi : ∀ t, i ≫ (θ t).asIso.hom = i) : ∃ f : A ⟶ C, f ≫ c = i := by
  let : Mono c.hom.hom := hc.1
  obtain ⟨f, hf⟩ := (hc.2 A.X i.hom.hom).mpr (fun t => by
    have h := congrArg (fun m => m.hom.hom) (hi t)
    rwa [Grp.comp_hom_hom] at h)
  let : IsMonHom f :=
    { one_hom := by
        apply (cancel_mono c.hom.hom).mp
        rw [Category.assoc, hf, IsMonHom.one_hom, IsMonHom.one_hom]
      mul_hom := by
        apply (cancel_mono c.hom.hom).mp
        rw [Category.assoc, hf, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
          tensorHom_comp_tensorHom_assoc, hf] }
  exact ⟨Grp.homMk f, Grp.hom_ext _ _ hf⟩

private theorem exists_factor_through_openSubgroup
    {k : Type u} [Field k]
    {U C G : GroupScheme (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType U.X.hom] [ConnectedSpace U.X.left]
    (j : G ⟶ C) [IsOpenImmersion j.hom.hom.left] (f : U ⟶ C) :
    ∃ a : U ⟶ G, a ≫ j = f := by
  let V := f.hom.hom.left ⁻¹' Set.range j.hom.hom.left
  have hVo : IsOpen V := (IsOpenImmersion.isOpen_range j.hom.hom.left).preimage
    f.hom.hom.left.continuous
  have hVc : IsClosed V := by
    apply isClosed_of_isOpen_of_mul_inv_mem U.X V hVo
    intro L _ _ b p q hp hq
    let lift (r : Over.mk b ⟶ U.X) (hr : Set.range r.left ⊆ V) : Over.mk b ⟶ G.X :=
      FiniteEtaleImage.liftOver j.hom.hom (r ≫ f.hom.hom) (by
        rintro _ ⟨z, rfl⟩
        exact hr ⟨z, rfl⟩)
    have hfac (r : Over.mk b ⟶ U.X) (hr : Set.range r.left ⊆ V) :
        lift r hr ≫ j.hom.hom = r ≫ f.hom.hom := FiniteEtaleImage.liftOver_fac _ _ _
    have h := congrArg (fun a => a.left) (show
        (p * q⁻¹) ≫ f.hom.hom = (lift p hp * (lift q hq)⁻¹) ≫ j.hom.hom by
      rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, GrpObj.inv_comp,
        hfac p hp, hfac q hq])
    rintro _ ⟨z, rfl⟩
    change f.hom.hom.left ((p * q⁻¹).left z) ∈ Set.range j.hom.hom.left
    refine ⟨(lift p hp * (lift q hq)⁻¹).left z, ?_⟩
    exact congrArg (fun m : (Over.mk b).left ⟶ C.X.left => m z) h.symm
  have hVne : V.Nonempty := by
    let x := IsLocalRing.closedPoint k
    refine ⟨η[U.X].left x, η[G.X].left x, ?_⟩
    have h : η[G.X] ≫ j.hom.hom = η[U.X] ≫ f.hom.hom := by
      rw [IsMonHom.one_hom, IsMonHom.one_hom]
    exact congrArg (fun m : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C.X => m.left x) h
  have hV : V = Set.univ := (show IsClopen V from ⟨hVc, hVo⟩).eq_univ hVne
  have hf : Set.range f.hom.hom.left ⊆ Set.range j.hom.hom.left := by
    rintro _ ⟨x, rfl⟩
    change x ∈ V
    rw [hV]
    exact Set.mem_univ _
  exact ⟨IdentityComponent.liftHom j f hf, IdentityComponent.liftHom_fac j f hf⟩

set_option maxHeartbeats 1500000 in
/-- **Kaletha–Prasad, 12.2.4 and 12.3.1(2).** The bounded part of a suitable
rational conjugate of the prescribed maximal split torus fixes each point
fixed by the finite chart action. -/
theorem thetaFixedPointTorus : ThetaFixedPointTorusStatement.{u} := by
  intro F _ _ _ _ H _ hH Θ _ _ hn θ C c hc G _ j hj hG B ρ hρ S i hi y hy
  let K := inertiaFixedField F
  let : IsOpenImmersion j.hom.hom.left := hj
  let : Mono j.hom.hom := Over.mono_of_mono_left _
  let : Mono c.hom.hom := hc.1
  let : Mono i.hom.hom := hi.1.2.mono_overHom
  let : Smooth G.X.hom := hG.smooth
  let : Smooth H.X.hom := hH.smooth
  have hS := hi.isSplitSubtorus.1
  let : Smooth S.toGrp.X.hom := hS.smooth
  let : ConnectedSpace S.toGrp.X.left := hS.connectedSpace
  let : IsAffineHom S.toGrp.X.hom := hS.isAffineHom
  let φ := j ≫ c
  let iH := i ≫ φ
  let : Mono iH.hom.hom := by
    dsimp only [iH, φ]
    simp only [Grp.comp_hom_hom]
    infer_instance
  have hiH : IsSplitSubtorus iH := ⟨hS, HomImage.isClosedSubgroup_of_mono iH⟩
  have hθ (t : Θ) : iH ≫ (θ t).asIso.hom = iH := by
    simp only [iH, φ, Category.assoc, hc.comp_aut_eq t]
  obtain ⟨P⟩ := nonempty_fixedTorusFacetData hρ iH hiH hθ y hy
  obtain ⟨q, hq, hqu⟩ :=
    exists_conjugate_fixedTorus_of_fixedTorusFacetData hρ hn iH hS hθ y P
  obtain ⟨iC, hiC⟩ := exists_factor_through_fixedPoints hc _ hq
  obtain ⟨iG, hiG⟩ := exists_factor_through_openSubgroup j iC
  have hiGφ : iG ≫ φ = iH ≫ (H.innerIso q).hom := by
    show iG ≫ j ≫ c = iH ≫ (H.innerIso q).hom
    rw [← Category.assoc, hiG, hiC]
  let : Mono (iG.hom.hom ≫ φ.hom.hom) := by
    rw [← Grp.comp_hom_hom, hiGφ, Grp.comp_hom_hom]
    infer_instance
  let : Mono iG.hom.hom := mono_of_mono iG.hom.hom φ.hom.hom
  have hiG' : IsSplitSubtorus iG := ⟨hS, HomImage.isClosedSubgroup_of_mono iG⟩
  have hconj := maximalSplitTorusConjugacy K G hG
  have hiGmax : IsMaximalSplitTorus iG := by
    obtain ⟨I, hI, ⟨e⟩⟩ := hS
    let : Finite I := hI
    exact IsSplitSubtorus.isMaximalSplitTorus_of_card_le hconj.2 hiG' hi I I e e le_rfl
  obtain ⟨g, e, he⟩ := hconj.1 S S i iG hi hiGmax
  refine ⟨g, fun s hs => ?_⟩
  have hs' : rationalPoints.map e.hom s ∈ characterValuationKernel (valuation F) S.toGrp :=
    IntegerValuation.map_mem_characterValuationKernel (valuation F) e.hom hs
  have heq : rationalPoints.map φ (g * rationalPoints.map i s * g⁻¹) =
      rationalPoints.map (iH ≫ (H.innerIso q).hom) (rationalPoints.map e.hom s) := by
    calc
      _ = rationalPoints.map φ (rationalPoints.map (i ≫ (G.innerIso g).hom) s) := by
        rw [rationalPoints.map_comp_apply i (G.innerIso g).hom s, rationalPoints_map_innerIso,
          MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      _ = rationalPoints.map ((i ≫ (G.innerIso g).hom) ≫ φ) s :=
        (rationalPoints.map_comp_apply _ φ s).symm
      _ = _ := by rw [he, Category.assoc, hiGφ, rationalPoints.map_comp_apply]
  change rationalPoints.map φ (g * rationalPoints.map i s * g⁻¹) • y = y
  rw [heq]
  exact hqu _ hs'

end Langlands.Geometry.Building
