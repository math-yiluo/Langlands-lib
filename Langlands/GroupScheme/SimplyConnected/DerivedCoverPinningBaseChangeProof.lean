import Langlands.GroupScheme.SimplyConnected.DerivedCoverPinningBaseChange
import Langlands.GroupScheme.CommutativeSubgroupIntersectionBaseChange
import Langlands.GroupScheme.Reductive.SplitPinningBaseChangeProof

/-! # Existence of base changes of derived-cover pinnings

Let `q` be a derived-cover pinning of a split pinning `p` of `G` over a field `k`, for a simply
connected derived cover `π : C → D`, `d : D → G`, and let `p_K` be a base change of `p` along a
field extension `K / k`. The torus of `q` is identified with the scheme-theoretic preimage
`T_sc = C ×_G T` of the pinned torus `T` of `p`. Base change commutes with this fibre product,
and the isomorphism of the torus of `p_K` with `T_K` identifies `(T_sc)_K` with the preimage of
the torus of `p_K` in `C_K`. Composing these identifications with the base change of the torus
isomorphism of `q` and with the torus isomorphism of any base change of the split pinning of `q`
gives a base change of `q` relative to `p_K`; its roots and coroots correspond because base
change of characters and cocharacters is compatible with homomorphisms of tori. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

namespace Langlands.GroupScheme.SplitPinning

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}

namespace DerivedCoverPinning

set_option hygiene false in
local notation "bK" => baseMap k K
set_option hygiene false in
local notation "dK" => (GroupScheme.baseChange (baseMap k K)).map d
set_option hygiene false in
local notation "πK" => (GroupScheme.baseChange (baseMap k K)).map π
set_option hygiene false in
local notation "ak" => p.derivedCoverChoice d π h
set_option hygiene false in
local notation "aK" => pK.pinning.derivedCoverChoice dK πK (h.fieldBaseChange K)

variable (pK : p.BaseChange K)

omit [IsAffineHom C.X.hom] in
private theorem baseChangeInclusion_eq :
    (GroupScheme.baseChange bK).map p.inclusion ≫ 𝟙 _ =
      CommGroupScheme.groupHom pK.torusIso.inv ≫ pK.pinning.inclusion := by
  rw [← pK.inclusion_eq, ← Category.assoc, Category.comp_id]
  change _ = CommGroupScheme.groupHom (pK.torusIso.inv ≫ pK.torusIso.hom) ≫ _
  rw [Iso.inv_hom_id]
  exact (Category.id_comp _).symm

omit [IsAffineHom C.X.hom] in
private theorem pinningInclusion_eq :
    pK.pinning.inclusion ≫ 𝟙 _ =
      CommGroupScheme.groupHom pK.torusIso.hom ≫ (GroupScheme.baseChange bK).map p.inclusion := by
  rw [Category.comp_id, pK.inclusion_eq]

omit [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] in
private theorem derivedMap_eq :
    (GroupScheme.baseChange bK).map (π ≫ d) ≫ 𝟙 _ = 𝟙 _ ≫ (πK ≫ dK) := by
  rw [Category.comp_id, Category.id_comp, Functor.map_comp]

omit [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] in
private theorem derivedMap_eq' :
    (πK ≫ dK) ≫ 𝟙 _ = 𝟙 _ ≫ (GroupScheme.baseChange bK).map (π ≫ d) := by
  rw [Category.comp_id, Category.id_comp, Functor.map_comp]

/-- The preimage of the torus of `p_K` in `C_K` agrees with the preimage of the base-changed
torus `T_K`, through the torus isomorphism of `p_K`. -/
def preimageTorusIso :
    subgroupIntersection ((GroupScheme.baseChange bK).map (π ≫ d))
        ((GroupScheme.baseChange bK).map p.inclusion) ≅
      subgroupIntersection (πK ≫ dK) pK.pinning.inclusion where
  hom := pullback.map _ _ _ _ (𝟙 _) (CommGroupScheme.groupHom pK.torusIso.inv) (𝟙 _)
    derivedMap_eq (baseChangeInclusion_eq pK)
  inv := pullback.map _ _ _ _ (𝟙 _) (CommGroupScheme.groupHom pK.torusIso.hom) (𝟙 _)
    derivedMap_eq' (pinningInclusion_eq pK)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
      change pullback.snd _ _ ≫ CommGroupScheme.groupHom (pK.torusIso.inv ≫ pK.torusIso.hom) = _
      rw [Iso.inv_hom_id]
      exact Category.comp_id _
  inv_hom_id := by
    apply pullback.hom_ext
    · simp
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
      change pullback.snd _ _ ≫ CommGroupScheme.groupHom (pK.torusIso.hom ≫ pK.torusIso.inv) = _
      rw [Iso.hom_inv_id]
      exact Category.comp_id _

/-- The base change of the preimage torus `T_sc` of `q` is the preimage of the torus of `p_K`. -/
def scTorusBaseChangeIso :
    (CommGroupScheme.baseChange bK).obj (ak).scTorus ≅ (aK).scTorus :=
  CommGroupScheme.isoOfGroupIso
    (subgroupIntersectionBaseChangeIso bK (π ≫ d) p.inclusion ≪≫ preimageTorusIso pK)

omit [IsAffineHom C.X.hom] in
theorem scTorusBaseChangeIso_hom_scInclusion :
    CommGroupScheme.groupHom (scTorusBaseChangeIso (h := h) pK).hom ≫ (aK).scInclusion =
      (GroupScheme.baseChange bK).map (ak).scInclusion := by
  change ((subgroupIntersectionBaseChangeIso bK (π ≫ d) p.inclusion).hom ≫
      pullback.map _ _ _ _ (𝟙 _) (CommGroupScheme.groupHom pK.torusIso.inv) (𝟙 _)
        derivedMap_eq (baseChangeInclusion_eq pK)) ≫ pullback.fst _ _ =
    (GroupScheme.baseChange bK).map (pullback.fst _ _)
  rw [Category.assoc, pullback.lift_fst, Category.comp_id]
  exact PreservesPullback.iso_hom_fst (GroupScheme.baseChange bK) (π ≫ d) p.inclusion

omit [IsAffineHom C.X.hom] in
theorem scTorusBaseChangeIso_hom_scToTorus :
    (scTorusBaseChangeIso (h := h) pK).hom ≫ (aK).scToTorus =
      (CommGroupScheme.baseChange bK).map (ak).scToTorus ≫ pK.torusIso.inv := by
  apply congrArg Additive.ofMul
  change ((subgroupIntersectionBaseChangeIso bK (π ≫ d) p.inclusion).hom ≫
      pullback.map _ _ _ _ (𝟙 _) (CommGroupScheme.groupHom pK.torusIso.inv) (𝟙 _)
        derivedMap_eq (baseChangeInclusion_eq pK)) ≫ pullback.snd _ _ =
    (GroupScheme.baseChange bK).map (pullback.snd _ _) ≫
      CommGroupScheme.groupHom pK.torusIso.inv
  rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
  congr 1
  exact PreservesPullback.iso_hom_snd (GroupScheme.baseChange bK) (π ≫ d) p.inclusion

variable (q : p.DerivedCoverPinning d π h) (cK : q.pinning.BaseChange K)

/-- The torus isomorphism of the base change of `q` built from a base change `c_K` of its split
pinning: the torus of `c_K` is `(T_sc)_K`, which is the preimage of the torus of `p_K`. -/
def coverTorusIso : cK.pinning.torus ≅ (aK).scTorus :=
  cK.torusIso ≪≫ (CommGroupScheme.baseChange bK).mapIso q.torusIso ≪≫ scTorusBaseChangeIso pK

theorem coverTorusIso_hom_scToTorus :
    (coverTorusIso pK q cK).hom ≫ (aK).scToTorus =
      cK.torusIso.hom ≫ (CommGroupScheme.baseChange bK).map (q.torusIso.hom ≫ (ak).scToTorus) ≫
        pK.torusIso.inv := by
  simp only [coverTorusIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    scTorusBaseChangeIso_hom_scToTorus, Functor.map_comp]

/-- A base change of a derived-cover pinning relative to `p_K`, built from any base change of its
split pinning. -/
def ofCoverBaseChange : q.BaseChange K pK where
  coverPinning := cK
  torusIso := coverTorusIso pK q cK
  inclusion_eq := by
    rw [← cK.inclusion_eq]
    change (CommGroupScheme.groupHom cK.torusIso.hom ≫
        (GroupScheme.baseChange bK).map (CommGroupScheme.groupHom q.torusIso.hom) ≫
          CommGroupScheme.groupHom (scTorusBaseChangeIso (h := h) pK).hom) ≫ (aK).scInclusion =
      CommGroupScheme.groupHom cK.torusIso.hom ≫ (GroupScheme.baseChange bK).map q.pinning.inclusion
    rw [← q.inclusion_eq, Category.assoc, Category.assoc, scTorusBaseChangeIso_hom_scInclusion,
      Functor.map_comp]
  root_eq := by
    intro i
    have hpK := (AddEquiv.eq_symm_apply _).2
      (pK.root_eq (pK.indexEquiv.symm (q.indexEquiv (cK.indexEquiv i))))
    have hcK := (AddEquiv.eq_symm_apply _).2 (cK.root_eq i)
    rw [characterLattice.congr_symm_apply] at hpK hcK
    rw [hpK, hcK, Equiv.apply_symm_apply, ← q.root_eq (cK.indexEquiv i),
      characterLattice.baseChange_precomp, coverTorusIso_hom_scToTorus]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  coroot_eq := by
    intro i
    have hpK := (AddEquiv.eq_symm_apply _).2
      (pK.coroot_eq (pK.indexEquiv.symm (q.indexEquiv (cK.indexEquiv i))))
    have hcK := cK.coroot_eq i
    rw [cocharacterLattice.congr_symm_apply] at hpK
    rw [cocharacterLattice.congr_apply] at hcK
    rw [hpK, Equiv.apply_symm_apply, ← q.coroot_eq (cK.indexEquiv i),
      cocharacterLattice.baseChange_comp, coverTorusIso_hom_scToTorus, ← hcK]
    simp only [Category.assoc]

@[simp] theorem ofCoverBaseChange_coverPinning : (ofCoverBaseChange pK q cK).coverPinning = cK :=
  rfl

end DerivedCoverPinning

/-- Base changes of derived-cover pinnings exist as soon as base changes of split pinnings do:
apply `DerivedCoverPinning.ofCoverBaseChange` to a base change of the split pinning of `q`. -/
theorem DerivedCoverPinning.baseChangeExists_of_splitPinning
    (hs : SplitPinning.BaseChangeExistsStatement.{u}) :
    DerivedCoverPinning.BaseChangeExistsStatement.{u} := by
  intro k K _ _ _ G D C _ _ p d π h q pK
  obtain ⟨cK⟩ := hs k K C q.pinning
  exact ⟨DerivedCoverPinning.ofCoverBaseChange pK q cK⟩

/-- Every derived-cover pinning has a base change along every field extension, relative to any
base change of the underlying split pinning. -/
theorem DerivedCoverPinning.baseChangeExists :
    DerivedCoverPinning.BaseChangeExistsStatement.{u} :=
  DerivedCoverPinning.baseChangeExists_of_splitPinning SplitPinning.baseChangeExists

end Langlands.GroupScheme.SplitPinning
