import Langlands.AbelianScheme.NodalNormalization
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import WeilConjectures.AlgebraicGeometry.Picard.Defs

/-! # Structure sheaf away from the nodes

The equalizer in `NodalNormalization` identifies the complement of the node points with the
parts of the normalization lying over that complement. The coordinate idempotents of the
product of section rings give a disjoint open decomposition, with one isomorphism from a
restricted normalization map onto each piece. These isomorphisms persist under base change.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme.NodalPicardLocalLift

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  (D : NodalNormalization p)

/-- The rational point of `X` given by the first branch of a node. -/
def nodeSection (e : Fin D.numNodes) : Spec (.of k) ⟶ X :=
  D.point false e ≫ D.ν (D.branch false e)

@[reassoc (attr := simp)]
lemma nodeSection_comp (e : Fin D.numNodes) : nodeSection D e ≫ p = 𝟙 _ := by
  rw [nodeSection, Category.assoc, D.ν_comp, D.point_comp]

/-- The set of images of the node sections in `X`. -/
def nodePoints : Set X := Set.range fun e ↦ nodeSection D e default

lemma finite_nodePoints : (nodePoints D).Finite := Set.finite_range _

private lemma isClosed_singleton_nodeSection (e : Fin D.numNodes) :
    IsClosed ({nodeSection D e default} : Set X) := by
  have : IsClosedImmersion (D.point false e) :=
    isClosedImmersion_of_comp_eq_id _ _ (D.point_comp false e)
  have : IsFinite (D.ν (D.branch false e)) := D.isFinite _
  have h : Set.range (nodeSection D e) = {nodeSection D e default} :=
    Set.range_eq_singleton fun x ↦ congrArg (nodeSection D e) (Subsingleton.elim x default)
  rw [← h]
  exact (D.point false e ≫ D.ν (D.branch false e)).isClosedMap.isClosed_range

lemma isClosed_subset_nodePoints {F : Set X} (hF : F ⊆ nodePoints D) : IsClosed F := by
  have heq : (⋃ x ∈ F, ({x} : Set X)) = F := by ext x; simp
  rw [← heq]
  refine ((finite_nodePoints D).subset hF).isClosed_biUnion fun x hx ↦ ?_
  obtain ⟨e, rfl⟩ := hF hx
  exact isClosed_singleton_nodeSection D e

/-- The open complement of the node points. -/
def nodeFree : X.Opens :=
  ⟨(nodePoints D)ᶜ, (isClosed_subset_nodePoints D (Set.Subset.refl _)).isOpen_compl⟩

private lemma bijective_app_of_le_nodeFree {V : X.Opens} (hV : V ≤ nodeFree D) :
    Function.Bijective fun (f : Γ(X, V)) (i : Fin D.numComponents) ↦ (D.ν i).app V f := by
  refine ⟨D.injective_app V, fun g ↦ ?_⟩
  obtain ⟨f, hf⟩ := D.exists_app_eq V g fun e h₀ _ ↦ by
    have h : nodeSection D e default ∈ V := h₀ (Opens.mem_top _)
    exact (hV h ⟨e, rfl⟩).elim
  exact ⟨f, funext hf⟩

private lemma baseChange_fst (i : Fin D.numComponents) (T : Over (Spec (.of k))) :
    D.baseChange i T ≫ pullback.fst p T.hom = pullback.fst (D.c i) T.hom ≫ D.ν i := by
  simp [NodalNormalization.baseChange]

/-- The normalization map on a base change is a pullback of the original map. -/
lemma isPullback_baseChange (i : Fin D.numComponents) (T : Over (Spec (.of k))) :
    IsPullback (D.baseChange i T) (pullback.fst (D.c i) T.hom) (pullback.fst p T.hom) (D.ν i) := by
  refine IsPullback.of_right ?_ (baseChange_fst D i T) (IsPullback.of_hasPullback p T.hom).flip
  simpa [NodalNormalization.baseChange, D.ν_comp] using (IsPullback.of_hasPullback (D.c i) T.hom).flip

lemma isFinite_baseChange (i : Fin D.numComponents) (T : Over (Spec (.of k))) :
    IsFinite (D.baseChange i T) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_baseChange D i T).flip (D.isFinite i)

private lemma subsingleton_sections_of_eq_bot {Y : Scheme.{u}} {V : Y.Opens} (h : V = ⊥) :
    Subsingleton Γ(Y, V) := CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty h)

section Decomposition

open scoped BigOperators

private def componentIdempotent (i : Fin D.numComponents) : Γ(X, nodeFree D) :=
  (bijective_app_of_le_nodeFree D le_rfl).2 (fun j ↦ if j = i then 1 else 0) |>.choose

private lemma app_componentIdempotent (i j : Fin D.numComponents) :
    (D.ν j).app (nodeFree D) (componentIdempotent D i) = if j = i then 1 else 0 :=
  congrFun ((bijective_app_of_le_nodeFree D le_rfl).2 (fun j ↦ if j = i then 1 else 0)).choose_spec j

private def componentOpen (i : Fin D.numComponents) : X.Opens :=
  X.basicOpen (componentIdempotent D i)

private lemma componentOpen_le (i : Fin D.numComponents) : componentOpen D i ≤ nodeFree D :=
  X.basicOpen_le _

private lemma preimage_componentOpen (i j : Fin D.numComponents) :
    D.ν j ⁻¹ᵁ componentOpen D i = if j = i then D.ν j ⁻¹ᵁ nodeFree D else ⊥ := by
  rw [componentOpen, Scheme.preimage_basicOpen, app_componentIdempotent]
  split <;> simp

private lemma pairwiseDisjoint_componentOpen :
    Pairwise (fun i j ↦ Disjoint (componentOpen D i) (componentOpen D j)) := by
  intro i j hij
  have h : componentIdempotent D i * componentIdempotent D j = 0 := by
    apply D.injective_app (nodeFree D)
    funext l
    dsimp only
    rw [map_mul, map_zero, app_componentIdempotent, app_componentIdempotent]
    by_cases hli : l = i
    · simp [hli, hij]
    · simp [hli]
  rw [disjoint_iff, componentOpen, componentOpen, ← Scheme.basicOpen_mul, h, Scheme.basicOpen_zero]

private lemma iSup_componentOpen : (⨆ i, componentOpen D i) = nodeFree D := by
  refine le_antisymm (iSup_le (componentOpen_le D)) ?_
  have hsum : ∑ i, componentIdempotent D i = 1 := by
    apply D.injective_app (nodeFree D)
    funext j
    dsimp only
    rw [map_sum, map_one]
    simp [app_componentIdempotent]
  have h : ∀ s : Finset (Fin D.numComponents),
      X.basicOpen (∑ i ∈ s, componentIdempotent D i) ≤ ⨆ i, componentOpen D i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (X.basicOpen_add_le _ _).trans (sup_le (le_iSup (componentOpen D) i) ih)
  simpa only [hsum, Scheme.basicOpen_one] using h Finset.univ

private lemma bijective_app_of_le_componentOpen {i : Fin D.numComponents} {V : X.Opens}
    (hV : V ≤ componentOpen D i) : Function.Bijective ((D.ν i).app V) := by
  have h := bijective_app_of_le_nodeFree D (hV.trans (componentOpen_le D i))
  have hbot (j : Fin D.numComponents) (hj : j ≠ i) : D.ν j ⁻¹ᵁ V = ⊥ := by
    refine le_bot_iff.mp ((D.ν j).preimage_mono hV |>.trans_eq ?_)
    simp [preimage_componentOpen, hj]
  constructor
  · intro a b hab
    apply h.1
    funext j
    by_cases hj : j = i
    · subst j
      exact hab
    · have := subsingleton_sections_of_eq_bot (hbot j hj)
      exact Subsingleton.elim _ _
  · intro s
    let g (j : Fin D.numComponents) : Γ(D.C j, D.ν j ⁻¹ᵁ V) :=
      if hj : j = i then hj.symm ▸ s else 0
    obtain ⟨f, hf⟩ := h.2 g
    exact ⟨f, (congrFun hf i).trans (dite_eq_left rfl)⟩

private lemma isIso_restrict_componentOpen (i : Fin D.numComponents) :
    IsIso (D.ν i ∣_ componentOpen D i) := by
  have : IsFinite (D.ν i) := D.isFinite i
  let B := componentOpen D i
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro x
  obtain ⟨V, hV, hx, hVB⟩ := exists_isAffineOpen_mem_and_subset x.property
  have hVB' : V ≤ B := hVB
  refine ⟨B.ι ⁻¹ᵁ V, hx, ?_⟩
  have hE : B.ι ''ᵁ (B.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hVB']
  refine ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict (D.ν i) B (B.ι ⁻¹ᵁ V) ≪≫ morphismRestrictEq _ hE)).mpr ?_
  exact (isIso_morphismRestrict_iff_isIso_app _ hV).mpr
    ((ConcreteCategory.isIso_iff_bijective _).mpr (bijective_app_of_le_componentOpen D hVB))

end Decomposition

private lemma isIso_restrict_of_isPullback {Z' Y' Z Y : Scheme.{u}} {f : Z ⟶ Y} {f' : Z' ⟶ Y'}
    {q : Y' ⟶ Y} {q' : Z' ⟶ Z} (h : IsPullback f' q' q f) (V : Y.Opens)
    (hV : IsIso (f ∣_ V)) : IsIso (f' ∣_ q ⁻¹ᵁ V) := by
  have he : f' ⁻¹ᵁ q ⁻¹ᵁ V = q' ⁻¹ᵁ f ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h.w]
  let r := q'.resLE (f ⁻¹ᵁ V) (f' ⁻¹ᵁ q ⁻¹ᵁ V) he.le
  have hp : IsPullback (f' ∣_ q ⁻¹ᵁ V) r (q ∣_ V) (f ∣_ V) := by
    refine IsPullback.of_bot ?_ ?_ (isPullback_morphismRestrict f V)
    · simpa only [r, Scheme.Hom.resLE_comp_ι, morphismRestrict_ι] using
        (isPullback_morphismRestrict f' (q ⁻¹ᵁ V)).paste_vert h
    · rw [← cancel_mono V.ι]
      simp only [Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι_assoc, r]
      simp only [morphismRestrict_ι_assoc, h.w]
  exact hp.isIso_fst_of_isIso hV

private lemma isIso_app_of_le {Y Z : Scheme.{u}} (f : Z ⟶ Y) {U V : Y.Opens} (hVU : V ≤ U)
    [IsIso (f ∣_ U)] : IsIso (f.app V) := by
  have h : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hVU]
  let r := Z.presheaf.map (eqToHom (image_morphismRestrict_preimage f U (U.ι ⁻¹ᵁ V))).op
  have : IsIso (f.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ V)) ≫ r) := by
    dsimp only [r]
    rw [← morphismRestrict_app]
    infer_instance
  rw [← h]
  exact IsIso.of_isIso_comp_right _ r

/-- The inverse image of the open complement of the nodes in `X ×_k T`. -/
def baseChangeNodeFree (T : Over (Spec (.of k))) : (pullback p T.hom).Opens :=
  pullback.fst p T.hom ⁻¹ᵁ nodeFree D

/-- Over any open of the base-changed complement of the nodes, the pullbacks to the
normalization maps give a bijection of sections with the product of the component sections. -/
theorem bijective_app_baseChange (T : Over (Spec (.of k)))
    {W : (pullback p T.hom).Opens} (hW : W ≤ baseChangeNodeFree D T) :
    Function.Bijective fun (f : Γ(pullback p T.hom, W)) (i : Fin D.numComponents) ↦
      (D.baseChange i T).app W f := by
  let Y := pullback p T.hom
  let q := pullback.fst p T.hom
  let B i := q ⁻¹ᵁ componentOpen D i
  let Wᵢ i := W ⊓ B i
  let ν i := D.baseChange i T
  have hCover : W ≤ ⨆ i, Wᵢ i := by
    intro y hy
    have hy' : q y ∈ ⨆ i, componentOpen D i := by
      rw [iSup_componentOpen D]
      exact hW hy
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy'
    exact Opens.mem_iSup.mpr ⟨i, hy, hi⟩
  have hPre (i : Fin D.numComponents) : ν i ⁻¹ᵁ Wᵢ i = ν i ⁻¹ᵁ W := by
    rw [Scheme.Hom.preimage_inf, inf_eq_left]
    dsimp only [B, ν, q]
    simp only [← Scheme.Hom.comp_preimage, baseChange_fst D]
    rw [Scheme.Hom.comp_preimage, preimage_componentOpen, ite_eq_left rfl,
      ← Scheme.Hom.comp_preimage, ← baseChange_fst D, Scheme.Hom.comp_preimage]
    exact (ν i).preimage_mono hW
  have hApp (i : Fin D.numComponents) : Function.Bijective ((ν i).app (Wᵢ i)) := by
    have := isIso_restrict_of_isPullback (isPullback_baseChange D i T) _
      (isIso_restrict_componentOpen D i)
    exact (ConcreteCategory.isIso_iff_bijective _).mp (isIso_app_of_le (ν i) inf_le_right)
  let ρ (i : Fin D.numComponents) := Y.presheaf.map (homOfLE (inf_le_left : Wᵢ i ≤ W)).op
  have hnat (i : Fin D.numComponents) (s : Γ(Y, W)) :
      (ν i).app (Wᵢ i) (ρ i s) =
        (pullback (D.c i) T.hom).presheaf.map (eqToHom (hPre i)).op ((ν i).app W s) := by
    unfold ρ
    rw [← CommRingCat.comp_apply, (ν i).naturality, CommRingCat.comp_apply]
    rfl
  have hIso (i : Fin D.numComponents) : Function.Bijective
      ((pullback (D.c i) T.hom).presheaf.map (eqToHom (hPre i)).op) :=
    ConcreteCategory.bijective_of_isIso _
  constructor
  · intro s t hst
    refine Y.sheaf.eq_of_locally_eq' Wᵢ W (fun _ ↦ homOfLE inf_le_left) hCover s t fun i ↦ ?_
    change ρ i s = ρ i t
    apply (hApp i).1
    have hi : (ν i).app W s = (ν i).app W t := congrFun hst i
    rw [hnat, hnat, hi]
  · intro g
    choose s hs using fun i ↦ (hApp i).2
      ((pullback (D.c i) T.hom).presheaf.map (eqToHom (hPre i)).op (g i))
    obtain ⟨f, hf, _⟩ := Y.sheaf.existsUnique_gluing' Wᵢ W (fun _ ↦ homOfLE inf_le_left) hCover s
      (fun i j ↦ by
        by_cases hij : i = j
        · subst j
          rfl
        · have hd : Wᵢ i ⊓ Wᵢ j = ⊥ := by
            apply le_bot_iff.mp
            intro y hy
            exact (disjoint_iff.mp (pairwiseDisjoint_componentOpen D hij) ▸
              show q y ∈ componentOpen D i ⊓ componentOpen D j from ⟨hy.1.2, hy.2.2⟩).elim
          exact (subsingleton_sections_of_eq_bot hd).allEq _ _)
    change ∀ i, ρ i f = s i at hf
    refine ⟨f, funext fun i ↦ (hIso i).1 ?_⟩
    rw [← hnat, hf i, hs i]

/-- A point over a rational section of the original scheme lies on the base-changed section. -/
lemma sectionBaseChange_apply_of_fst_eq {σ : Spec (.of k) ⟶ X} (hσ : σ ≫ p = 𝟙 _)
    (T : Over (Spec (.of k))) {z : ↥(pullback p T.hom)}
    (hz : pullback.fst p T.hom z = σ default) :
    sectionBaseChange p σ hσ T (pullback.snd p T.hom z) = z := by
  have h : IsPullback (sectionBaseChange p σ hσ T) T.hom (pullback.fst p T.hom) σ := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback p T.hom).flip
    simpa only [sectionBaseChange_snd, hσ] using IsPullback.of_id_fst (f := T.hom)
  obtain ⟨t, ht, _⟩ := Scheme.exists_preimage_of_isPullback h z default hz
  have ht' : pullback.snd p T.hom z = t := by
    rw [← ht, ← Scheme.Hom.comp_apply, sectionBaseChange_snd]
    rfl
  exact ht' ▸ ht

end Langlands.AbelianScheme.NodalPicardLocalLift
