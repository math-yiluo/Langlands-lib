import Langlands.GroupScheme.Loop.ComponentValuation
import Langlands.GroupScheme.Loop.NeronComponentsProof

/-! # The neutral square and the valuation on components -/

noncomputable section

universe u v w

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor IdentityComponent RelativeIdentityComponent Langlands.Topology
open scoped HenselianComponents

/-- The restriction of a homomorphism of smooth models to their relative
identity components is well defined and unique. -/
theorem neutral_square {S : Scheme.{u}} {G J H N : GroupScheme S}
    [Smooth G.X.hom] {i : J ⟶ G} {j : N ⟶ H} (f : G ⟶ H)
    (hi : IsRelativeIdentityComponent G i) (hj : IsRelativeIdentityComponent H j) :
    ∃! g : J ⟶ N, g ≫ j = i ≫ f := by
  have : IsOpenImmersion j.hom.hom.left := hj.isOpenImmersion
  have h : Set.range (i ≫ f).hom.hom.left ⊆ Set.range j.hom.hom.left := by
    rw [hj.range_eq_underlyingSet]
    apply (inRelativeIdentityComponent_iff_range_subset H _).mp
    intro s
    let b := S.fromSpecResidueField s
    let k := (baseChange b).map (i ≫ f)
    have : ConnectedSpace (residueFiber J s).X.left :=
      connectedSpace_of_isRelativeIdentityComponent (smoothBaseChange _ G inferInstance J i hi _ b)
    exact range_subset_identitySet (residueFiber H s) k.hom.hom η[(residueFiber J s).X]
      (IsMonHom.one_hom k.hom.hom)
  exact ⟨liftHom j (i ≫ f) h, liftHom_fac _ _ _, fun _ e =>
    hom_ext_of_isOpenImmersion j (e.trans (liftHom_fac _ _ _).symm)⟩

private theorem identify {L : Type u} [Group L] {D : Type v} [Group D] {Λ : Type w} [Group Λ]
    (p : L →* D) (q : L →* Λ) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : ∀ x, p x = 1 ↔ q x = 1) : ∃! e : D ≃* Λ, ∀ x, e (p x) = q x := by
  have he : p.ker = q.ker := SetLike.ext h
  let a := QuotientGroup.quotientKerEquivOfSurjective p hp
  let e := a.symm.trans ((QuotientGroup.quotientMulEquivOfEq he).trans
    (QuotientGroup.quotientKerEquivOfSurjective q hq))
  have heq (x : L) : e (p x) = q x := by
    have hx : a (QuotientGroup.mk x) = p x := rfl
    unfold e
    rw [MulEquiv.trans_apply, ← hx, a.symm_apply_apply, MulEquiv.trans_apply,
      QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  refine ⟨e, heq, fun e' he' => ?_⟩
  ext d
  obtain ⟨x, rfl⟩ := hp d
  exact (he' x).trans (heq x).symm

section
variable {K : Type u} [Field K] {G J H N : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}

private theorem target_square {i : J ⟶ G} {j : N ⟶ H} {f : G ⟶ H} {g : J ⟶ N}
    (h : g ≫ j = i ≫ f) (x) :
    targetLoop j (targetLoop g x) = targetLoop f (targetLoop i x) := by
  change (x ≫ g.hom.hom) ≫ j.hom.hom = (x ≫ i.hom.hom) ≫ f.hom.hom
  exact (Category.assoc x g.hom.hom j.hom.hom).trans
    ((congrArg (fun a : J ⟶ H => x ≫ a.hom.hom) h).trans
      (Category.assoc x i.hom.hom f.hom.hom).symm)

private theorem kernel_test [Smooth H.X.hom] [IsAffineHom H.X.hom]
    [IsCommMonObj N.X] [Smooth N.X.hom] [IsAffineHom N.X.hom]
    (ht : TwistedTorsorStatement.{u}) {i : J ⟶ G} {j : N ⟶ H} {f : G ⟶ H} {g : J ⟶ N}
    (hj : IsRelativeIdentityComponent H j) (hb : Function.Bijective (targetLoop j))
    (h : g ≫ j = i ≫ f) (x) :
    let A := CommAlgCat.of (CommRingCat.of K) K
    letI : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
    picardLoop ht (k := CommRingCat.of K) N A (targetLoop g x) = 1 ↔
      ∃ y, targetLoop f (targetLoop i x) = sectionLoop H y ∧ reductionComponent K H y = 1 := by
  intro A
  let : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
  have hs : Function.Surjective (algebraMap (PowerSeries K) K) :=
    fun y => ⟨PowerSeries.C y, PowerSeries.constantCoeff_C y⟩
  rw [← MonoidHom.mem_ker, picardLoop_ker, ← target_square h]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨rationalPoints.map j z, ?_, ?_⟩
    · rw [← hz, targetLoop_sectionLoop]
    · rw [← MonoidHom.mem_ker, reductionComponent_ker hs hj]
      exact ⟨z, rfl⟩
  · rintro ⟨y, hy, hr⟩
    rw [← MonoidHom.mem_ker, reductionComponent_ker hs hj] at hr
    obtain ⟨z, rfl⟩ := hr
    exact ⟨z, hb.1 ((targetLoop_sectionLoop j z).trans hy.symm)⟩

end

set_option maxHeartbeats 1500000 in
/-- Factoring through the connected model computes the component projection's
kernel. Surjectivity then fixes the valuation isomorphism and its values on
all classes coming from integral sections. -/
theorem componentValuation : ComponentValuationStatement.{u,v} := by
  intro K _ _ ht G J H N _ _ _ _ _ _ _ _ _ _ _ _ i j f hi hj b hcG hcH hf P Q R hQ hR A S Λ _ v hv hk
  let X := (Picard.functorOfTwists ht J).obj A
  let : TopologicalSpace X := P.geometricTopology
  let : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
  have hs := neutral_square f hi hj
  refine ⟨hs, ?_⟩
  obtain ⟨g, h, _⟩ := hs
  have hi' : IsIso ((baseChange b).map i) := hi.isIso_field (LaurentSeries K)
  have hj' : IsIso ((baseChange b).map j) := hj.isIso_field (LaurentSeries K)
  have hg : IsIso ((baseChange b).map g) := by
    apply (isIso_comp_right_iff _ ((baseChange b).map j)).mp
    rw [← Functor.map_comp, h, Functor.map_comp]
    infer_instance
  obtain ⟨_, _, _, _, hZ, hmul, _⟩ := neronComponents ht J N H g j hj hcH hg P Q R hQ hR
  refine ⟨hmul, ?_⟩
  let c := componentProjection X
  obtain ⟨_, hr, hb, _⟩ := neutralCosets ht G J i hi hcG
  have hb' : Function.Bijective (targetLoop j) := bijective_loops j hj' A
  have he := identify (c.comp (picardLoop ht J A)) (v.comp (targetLoop i))
    ((componentProjection_surjective X).comp (picardLoop_surjective J ht)) (hv.comp hb.2)
  have hk' (x) : c (picardLoop ht J A x) = 1 ↔ v (targetLoop i x) = 1 := by
    change picardLoop ht J A x ∈ ((componentProjection X).ker : Set X) ↔ _
    rw [componentProjection_ker, ← hZ]
    have hext : ((picardExtension ht g).app A).hom (picardLoop ht J A x) =
        picardLoop ht N A (targetLoop g x) := extendClass_ofLoop ht g (A := A) x
    change ((picardExtension ht g).app A).hom (picardLoop ht J A x) = 1 ↔ _
    rw [hext]
    exact Iff.trans (kernel_test ht hj hb' h x) (hk _).symm
  obtain ⟨e, heq, hu⟩ := he hk'
  refine ⟨e, ⟨heq, ?_⟩, fun e' h' => hu e' h'.1⟩
  intro δ hδ
  have hd (y) : e (c (δ (reductionComponent K G y))) = v (sectionLoop G y) := by
    obtain ⟨x, hx⟩ := hb.2 (sectionLoop G y)
    rw [hδ y x hx, ← hx]
    exact heq x
  refine ⟨hd, fun t => ?_⟩
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    obtain ⟨y, rfl⟩ := hr s
    exact ⟨y, (hd y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨reductionComponent K G y, rfl⟩, hd y⟩

end Langlands.GroupScheme.Loop
