import Langlands.GroupScheme.Reductive.GaloisPinnedTorusInversionStatement
import Langlands.GroupScheme.Descent.GaloisConjugateDifferential
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Reductive.PinnedRigidityProof
import Langlands.GroupScheme.Absolute.RegularCocharacterWeights
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights
import Langlands.GroupScheme.Torus.Lattice
import Langlands.AbelianScheme.KernelBaseChange

/-!
# Proof of Galois descent of a pinned automorphism inverting a maximal torus

This file proves `Langlands.GroupScheme.GaloisPinnedTorusInversionStatement`. For each
`σ ∈ Gal(K/k)`, the conjugate `ψ'` of `ψ` by `Spec σ` (`descentConjugate`) again inverts the torus
of the pinning, because that torus comes from `T` over `k` through `j`. Its differential carries
each simple-root vector of `p` to a vector of `Y`, by the Galois stability of both sets of
vectors and the semilinear compatibility of differentials with conjugation. Hence the
automorphism `ψ⁻¹ ∘ ψ'` (that is, `ψ' ≪≫ ψ.symm`: first `ψ'`, then `ψ⁻¹`) is the identity on the
torus and carries each simple-root vector of `p` to a simple-root vector of `p`, which must lie in
the same root space; so it fixes the pinning, and pinned rigidity (`pinnedAutomorphismRigidity`)
gives `ψ' = ψ`. Galois descent of homomorphisms (`Descent.GaloisHom.iso`) then produces `φ`, and
faithfulness of base change along `k → K` shows that `φ` inverts `T`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme.SplitExistence
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

local instance galoisPinnedTorusInversionProofBaseChangeAffine {k K : Type u} [Field k]
    [Field K] [Algebra k K] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

section TorusInversion

variable {S S' : Scheme.{u}}

private theorem groupHom_comp_groupHom {C D E : CommGroupScheme S} (f : C ⟶ D) (g : D ⟶ E) :
    CommGroupScheme.groupHom (f ≫ g) =
      CommGroupScheme.groupHom f ≫ CommGroupScheme.groupHom g :=
  rfl

/-- The homomorphism `-1` of a commutative group scheme inverts every point. -/
theorem comp_groupHom_neg_one {C : CommGroupScheme S} {U : Over S} (x : U ⟶ C.X) :
    x ≫ (CommGroupScheme.groupHom (-𝟙 C)).hom.hom = x⁻¹ := by
  rw [← neg_one_zsmul, comp_groupHom_zsmul, zpow_neg_one]
  congr 1

/-- Base change carries the homomorphism `-1` of a commutative group scheme to `-1`. -/
theorem baseChange_map_groupHom_neg_one (b : S' ⟶ S) (C : CommGroupScheme S) :
    (GroupScheme.baseChange b).map (CommGroupScheme.groupHom (-𝟙 C)) =
      CommGroupScheme.groupHom (-𝟙 ((CommGroupScheme.baseChange b).obj C)) := by
  apply hom_ext_points
  intro U x
  refine Eq.trans ?_ (comp_groupHom_neg_one (C := (CommGroupScheme.baseChange b).obj C) x).symm
  apply (baseChangePointsEquiv b C.toGrp U).injective
  rw [map_inv]
  refine (baseChangePointsEquiv_comp b _ U x).trans ?_
  exact comp_groupHom_neg_one _

/-- If `i = e ≫ j_{S'}` for an isomorphism `e : P ≅ T_{S'}` and `ψ` restricts to inversion on
`P` through `i`, then `j_{S'} ≫ ψ` is the base change of `-1 : T → T` followed by `j_{S'}`. -/
theorem baseChange_comp_eq_of_inversion (b : S' ⟶ S) {G : GroupScheme S}
    {T : CommGroupScheme S} (j : T.toGrp ⟶ G) {P : CommGroupScheme S'}
    (i : P.toGrp ⟶ (GroupScheme.baseChange b).obj G)
    (e : P ≅ (CommGroupScheme.baseChange b).obj T)
    (ψ : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj G)
    (hinc : i = CommGroupScheme.groupHom e.hom ≫ (GroupScheme.baseChange b).map j)
    (hψ : i ≫ ψ = CommGroupScheme.groupHom (-𝟙 P) ≫ i) :
    (GroupScheme.baseChange b).map j ≫ ψ =
      (GroupScheme.baseChange b).map (CommGroupScheme.groupHom (-𝟙 T)) ≫
        (GroupScheme.baseChange b).map j := by
  have hJ : (GroupScheme.baseChange b).map j = CommGroupScheme.groupHom e.inv ≫ i := by
    rw [hinc, ← Category.assoc, ← groupHom_comp_groupHom, Iso.inv_hom_id]
    exact (Category.id_comp _).symm
  have hneg : e.inv ≫ (-𝟙 P) ≫ e.hom = -𝟙 ((CommGroupScheme.baseChange b).obj T) := by
    rw [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, Iso.inv_hom_id]
  calc (GroupScheme.baseChange b).map j ≫ ψ
      = CommGroupScheme.groupHom e.inv ≫ (i ≫ ψ) := by rw [hJ, Category.assoc]
    _ = CommGroupScheme.groupHom (e.inv ≫ (-𝟙 P) ≫ e.hom) ≫
          (GroupScheme.baseChange b).map j := by
        rw [hψ, hinc, groupHom_comp_groupHom, groupHom_comp_groupHom]
        simp only [Category.assoc]
    _ = _ := by rw [hneg, baseChange_map_groupHom_neg_one]

end TorusInversion

/-- If `j_S ≫ f = t_S ≫ j_S` for homomorphisms `j`, `t` defined over `B`, then the conjugate of
`f` by `a` agrees with `f` after `j_S`. -/
theorem baseChange_comp_descentConjugate {B S : Scheme.{u}} (b : S ⟶ B) (a : S ⟶ S)
    (ha : a ≫ b = b) {T G : GroupScheme B} (j : T ⟶ G) (t : T ⟶ T)
    (f : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj G)
    (hJ : (GroupScheme.baseChange b).map j ≫ f =
      (GroupScheme.baseChange b).map t ≫ (GroupScheme.baseChange b).map j) :
    (GroupScheme.baseChange b).map j ≫ descentConjugate b a ha f =
      (GroupScheme.baseChange b).map j ≫ f := by
  calc (GroupScheme.baseChange b).map j ≫ descentConjugate b a ha f
      = descentConjugate b a ha ((GroupScheme.baseChange b).map j) ≫
          descentConjugate b a ha f := by
        rw [descentConjugate_baseChange]
    _ = descentConjugate b a ha ((GroupScheme.baseChange b).map j ≫ f) :=
        (descentConjugate_comp _ _ _ _ _).symm
    _ = descentConjugate b a ha
          ((GroupScheme.baseChange b).map t ≫ (GroupScheme.baseChange b).map j) := by
        rw [hJ]
    _ = (GroupScheme.baseChange b).map t ≫ (GroupScheme.baseChange b).map j := by
        rw [descentConjugate_comp, descentConjugate_baseChange, descentConjugate_baseChange]
    _ = (GroupScheme.baseChange b).map j ≫ f := hJ.symm

section Rigidity

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom]

/-- Let `p` be a split pinning of `G` and `ψ`, `ψ'` automorphisms of `G` that agree on the torus
of `p`. If the differential of `ψ'` carries each simple-root vector of `p` to the image under the
differential of `ψ` of some simple-root vector of `p`, then `ψ' = ψ`. -/
theorem hom_eq_of_torus_of_rootVector (p : SplitPinning G) (ψ ψ' : G ≅ G)
    (htor : p.inclusion ≫ ψ'.hom = p.inclusion ≫ ψ.hom)
    (hstep : ∀ c : p.base.support, ∃ c' : p.base.support,
      Lie.targetMapLinear ψ'.hom (CommRingCat.of K) (p.pinning.rootVector c) =
        Lie.targetMapLinear ψ.hom (CommRingCat.of K) (p.pinning.rootVector c')) :
    ψ'.hom = ψ.hom := by
  -- The automorphism `ψ' ψ⁻¹` is the identity on the torus.
  have hθT : p.inclusion ≫ (ψ' ≪≫ ψ.symm).hom = p.inclusion := by
    rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, htor, Category.assoc, ψ.hom_inv_id,
      Category.comp_id]
  -- It fixes every simple-root vector of `p`.
  have hθL : ∀ c : p.base.support,
      Lie.targetMapLinear (ψ' ≪≫ ψ.symm).hom (CommRingCat.of K) (p.pinning.rootVector c) =
        p.pinning.rootVector c := by
    intro c0
    obtain ⟨c', hc'⟩ := hstep c0
    have hval : Lie.targetMapLinear (ψ' ≪≫ ψ.symm).hom (CommRingCat.of K)
        (p.pinning.rootVector c0) = p.pinning.rootVector c' := by
      rw [Iso.trans_hom, Iso.symm_hom, Lie.targetMapLinear_comp, LinearMap.comp_apply, hc',
        Lie.targetMapLinear_hom_inv]
    have hmem0 := lieKernelHomLinear_mem_weightSpace_of_transport (i := p.inclusion)
      (j := p.inclusion) (Iso.refl p.torus) (ψ' ≪≫ ψ.symm).hom
      (by rw [hθT]; exact (Category.id_comp _).symm) (p.rootDatum.root c0)
      (p.pinning.rootVector_mem c0)
    rw [characterLattice.congr_apply, Iso.refl_inv, Category.id_comp, hval] at hmem0
    rw [hval]
    by_contra hne
    have hroot : p.rootDatum.root c0 ≠ p.rootDatum.root c' := by
      intro h
      apply hne
      rw [Subtype.ext (p.rootDatum.root.injective h)]
    let : Smooth G.X.hom := p.isConnectedReductive.smooth
    exact p.pinning.rootVector_ne_zero c'
      ((Submodule.disjoint_def.mp (weightSpace_disjoint p.isSplitTorus p.inclusion hroot)) _
        hmem0 (p.pinning.rootVector_mem c'))
  have hθ := pinnedAutomorphismRigidity K G p (ψ' ≪≫ ψ.symm) hθT hθL
  have h := congrArg Iso.hom hθ
  rw [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.comp_inv_eq, Category.id_comp] at h
  exact h

end Rigidity

section Conjugate

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Let `σ ∈ Aut_k(K)` permute the simple-root vectors of `p` and those of `Y` through the
canonical semilinear Galois maps, let `f` send the vector of `p` at each `α` to the vector of `Y`
at `-α`, and let the differential of `f'` be the conjugate of that of `f` by `σ`. Then the
differential of `f'` carries each simple-root vector of `p` to the image under the differential
of `f` of some simple-root vector of `p`. -/
theorem exists_targetMapLinear_rootVector_of_galois
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
    (Y : RootPinning p.inclusion p.rootDatum (negBase p.base)) (σ : K ≃ₐ[k] K)
    (f f' : (GroupScheme.baseChange (algebraBaseMap k K)).obj G ⟶
      (GroupScheme.baseChange (algebraBaseMap k K)).obj G)
    (hp : ∀ a : p.base.support, ∃ a' : p.base.support,
      Lie.baseChangeGaloisEquiv k K G σ.symm (p.pinning.rootVector a) =
        p.pinning.rootVector a')
    (hY : ∀ a : (negBase p.base).support, ∃ a' : (negBase p.base).support,
      Lie.baseChangeGaloisEquiv k K G σ (Y.rootVector a) = Y.rootVector a')
    (hfL : ∀ a : (negBase p.base).support,
      Lie.targetMapLinear f (CommRingCat.of K)
          (p.pinning.rootVector (ChevalleyData.negSimple a)) =
        Y.rootVector a)
    (hdiff : ∀ x, Lie.targetMapLinear f' (CommRingCat.of K) (Lie.baseChangeGaloisEquiv k K G σ x) =
      Lie.baseChangeGaloisEquiv k K G σ (Lie.targetMapLinear f (CommRingCat.of K) x))
    (c0 : p.base.support) :
    ∃ c' : p.base.support,
      Lie.targetMapLinear f' (CommRingCat.of K) (p.pinning.rootVector c0) =
        Lie.targetMapLinear f (CommRingCat.of K) (p.pinning.rootVector c') := by
  obtain ⟨c1, hc1⟩ := hp c0
  have hc0 : p.pinning.rootVector c0 =
      Lie.baseChangeGaloisEquiv k K G σ (p.pinning.rootVector c1) := by
    rw [← hc1, ← baseChangeGaloisEquiv_symm_apply, LinearEquiv.apply_symm_apply]
  have hneg : p.rootDatum.reflectionPerm (p.rootDatum.reflectionPerm c1 c1)
      (p.rootDatum.reflectionPerm c1 c1) = c1 :=
    negIndex_negIndex _ (c1 : p.rootIndex)
  let a1 : (negBase p.base).support :=
    ⟨p.rootDatum.reflectionPerm c1 c1, mem_negBase_support.2 (by rw [hneg]; exact c1.2)⟩
  have ha1 : ChevalleyData.negSimple a1 = c1 := Subtype.ext hneg
  obtain ⟨a2, ha2⟩ := hY a1
  refine ⟨ChevalleyData.negSimple a2, ?_⟩
  rw [hfL a2, hc0, hdiff, ← ha1, hfL, ha2]

/-- Under the hypotheses of `GaloisPinnedTorusInversionStatement`, `ψ` equals its conjugate by
`Spec σ` for every `σ ∈ Aut_k(K)`. -/
theorem descentConjugate_eq_of_pinnedTorusInversion
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (j : T.toGrp ⟶ G)
    (p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
    (eT : p.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
    (Y : RootPinning p.inclusion p.rootDatum (negBase p.base))
    (ψ : (GroupScheme.baseChange (algebraBaseMap k K)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap k K)).obj G)
    (hinc : p.inclusion = CommGroupScheme.groupHom eT.hom ≫
      (GroupScheme.baseChange (algebraBaseMap k K)).map j)
    (hp : ∀ (σ : K ≃ₐ[k] K) (a : p.base.support), ∃ a' : p.base.support,
      Lie.baseChangeGaloisEquiv k K G σ (p.pinning.rootVector a) =
        p.pinning.rootVector a')
    (hY : ∀ (σ : K ≃ₐ[k] K) (a : (negBase p.base).support), ∃ a' : (negBase p.base).support,
      Lie.baseChangeGaloisEquiv k K G σ (Y.rootVector a) = Y.rootVector a')
    (hψT : p.inclusion ≫ ψ.hom = CommGroupScheme.groupHom (-𝟙 p.torus) ≫ p.inclusion)
    (hψL : ∀ a : (negBase p.base).support,
      Lie.targetMapLinear ψ.hom (CommRingCat.of K)
          (p.pinning.rootVector (ChevalleyData.negSimple a)) =
        Y.rootVector a)
    (σ : K ≃ₐ[k] K) :
    descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ) (galoisBaseMap_over k K σ)
      ψ.hom = ψ.hom := by
  have hJ := baseChange_comp_eq_of_inversion (algebraBaseMap k K) j p.inclusion eT ψ.hom hinc hψT
  have htor := baseChange_comp_descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
    (galoisBaseMap_over k K σ) j (CommGroupScheme.groupHom (-𝟙 T)) ψ.hom hJ
  have hdiff := targetMapLinear_descentConjugate_baseChangeGaloisEquiv k K σ ψ.hom
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : (GroupScheme.baseChange (algebraBaseMap k K)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap k K)).obj G,
      ψ'.hom = descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
        (galoisBaseMap_over k K σ) ψ.hom :=
    ⟨⟨descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ) (galoisBaseMap_over k K σ)
        ψ.hom,
      descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ) (galoisBaseMap_over k K σ)
        ψ.inv,
      by rw [← descentConjugate_comp, ψ.hom_inv_id, descentConjugate_id],
      by rw [← descentConjugate_comp, ψ.inv_hom_id, descentConjugate_id]⟩, rfl⟩
  rw [← hψ'] at htor hdiff ⊢
  refine hom_eq_of_torus_of_rootVector p ψ ψ' ?_
    (exists_targetMapLinear_rootVector_of_galois G p Y σ ψ.hom ψ'.hom (hp σ.symm) (hY σ) hψL
      hdiff)
  rw [hinc, Category.assoc, Category.assoc, htor]

end Conjugate

/-- Galois descent of a pinned automorphism inverting a maximal torus. -/
theorem galoisPinnedTorusInversion : GaloisPinnedTorusInversionStatement.{u} := by
  intro k K _ _ _ _ _ G _ T j p eT Y ψ hinc hp hY hψT hψL
  have hf : ∀ σ : K ≃ₐ[k] K,
      (GroupScheme.baseChange (galoisBaseMap k K σ)).map ψ.hom ≫
          (descentBaseChangeIso (algebraBaseMap k K) (galoisBaseMap k K σ)
            (galoisBaseMap_over k K σ) G).hom =
        (descentBaseChangeIso (algebraBaseMap k K) (galoisBaseMap k K σ)
          (galoisBaseMap_over k K σ) G).hom ≫ ψ.hom := fun σ =>
    (descentConjugate_eq_iff _ _ _ ψ.hom).1
      (descentConjugate_eq_of_pinnedTorusInversion G T j p eT Y ψ hinc hp hY hψT hψL σ)
  refine ⟨Descent.GaloisHom.iso ψ.hom hf, Descent.GaloisHom.baseChange_iso_hom ψ.hom hf, ?_⟩
  have hJ := baseChange_comp_eq_of_inversion (algebraBaseMap k K) j p.inclusion eT ψ.hom hinc hψT
  let b := algebraBaseMap k K
  let : Surjective b := (fieldExtension_fpqc k K).1
  let : Flat b := (fieldExtension_fpqc k K).2.1
  let : QuasiCompact b := (fieldExtension_fpqc k K).2.2
  apply Grp.hom_ext
  apply (Over.pullback b).map_injective
  change ((GroupScheme.baseChange b).map (j ≫ (Descent.GaloisHom.iso ψ.hom hf).hom)).hom.hom =
    ((GroupScheme.baseChange b).map (CommGroupScheme.groupHom (-𝟙 T) ≫ j)).hom.hom
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    Descent.GaloisHom.baseChange_iso_hom, hJ]

end Langlands.GroupScheme
