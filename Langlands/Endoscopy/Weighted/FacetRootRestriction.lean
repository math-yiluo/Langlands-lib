import Langlands.Endoscopy.Weighted.KostantLevi
import Langlands.GroupScheme.Reductive.RootDatumSubgroupCoroots
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.GroupScheme.Reductive.BasedRootDatumProjection
import Langlands.GroupScheme.Reductive.SplitKillingForm
import Langlands.GroupScheme.Lie.Functoriality

/-! # Restricting the integral root coordinates along the differential -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LeviCoordinates

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {K : Type u} [Field K]
  {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {p : SplitPinning G} {q : SplitPinning H} (L : LeviCoordinates p D R)
  {j : H ⟶ G} [Mono j.hom.hom] {e : p.torus ≅ q.torus}
  (he : (CommGroupScheme.groupHom e.hom ≫ q.inclusion) ≫ j = p.inclusion)

/-- Pull the subgroup root datum back to the ambient torus. -/
theorem transportedDatum (e : p.torus ≅ q.torus) :
    IsRootDatumOf (CommGroupScheme.groupHom e.hom ≫ q.inclusion)
      (torusTransportRootDatum e.symm q.rootDatum) := by
  refine q.isRootDatum.torusTransport e.symm (Iso.refl H) ?_
  rw [Iso.refl_hom, Category.comp_id, ← Category.assoc]
  change q.inclusion = CommGroupScheme.groupHom (e.inv ≫ e.hom) ≫ q.inclusion
  rw [Iso.inv_hom_id]
  exact (Category.id_comp _).symm

include he in
/-- A nonzero vector of an ambient root line is in the image precisely when
that character is a root of the subgroup on the common torus. -/
theorem root_iff_mem_range {χ : characterLattice p.torus} (hχ : χ ∈ roots p.inclusion)
    {v : Additive (lieKernel G K)} (hv : v ∈ weightSpace p.inclusion χ) (hn : v ≠ 0) :
    χ ∈ roots (CommGroupScheme.groupHom e.hom ≫ q.inclusion) ↔
      v ∈ LinearMap.range (Lie.targetMapLinear j K) := by
  let t := CommGroupScheme.groupHom e.hom ≫ q.inclusion
  have hh : ∀ z, Lie.targetMapLinear j K z ∈ weightSpace p.inclusion χ ↔ z ∈ weightSpace t χ := by
    intro z
    rw [← he]
    exact lieKernelHomLinear_mem_weightSpace_iff j t χ z
  constructor
  · intro h
    obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp h.2
    have h1 := (hh z).mpr hz
    have h2 : Lie.targetMapLinear j K z ≠ 0 := by
      rw [← map_zero (Lie.targetMapLinear j K)]
      exact (Lie.targetMapLinear_injective j K).ne hz0
    obtain ⟨b⟩ := splitRootLieLine K G p.isConnectedReductive p.torus p.isSplitTorus p.inclusion
      p.isMaximalTorus χ hχ
    have hdim := b.finrank_eq.symm.trans (Module.finrank_self K)
    let Z : weightSpace p.inclusion χ := ⟨_, h1⟩
    have hnz : Z ≠ 0 := fun h => h2 (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' Z hnz).mp hdim ⟨v, hv⟩
    refine ⟨c • z, ?_⟩
    rw [map_smul]
    exact congrArg Subtype.val hc
  · rintro ⟨z, rfl⟩
    refine ⟨hχ.1, (Submodule.ne_bot_iff _).mpr ⟨z, (hh z).mp hv, ?_⟩⟩
    rintro rfl
    exact hn (map_zero _)

variable {raw : R → Additive (lieKernel G K)}
  (hw : ∀ a : R, raw a ∈ weightSpace p.inclusion (L.weight (D.datum.root a)))
  (hn : ∀ a : R, raw a ≠ 0) (sub : S ⊆ R)
  (hs : ∀ a : R, raw a ∈ LinearMap.range (Lie.targetMapLinear j K) ↔ a.val ∈ S)

include he hw hn sub hs in
/-- Identify the subgroup roots using the support of the ambient root lines. -/
theorem range_subgroup_roots :
    Set.range (torusTransportRootDatum e.symm q.rootDatum).root =
      Set.range (fun a : S => L.weight (D.datum.root a)) := by
  rw [(transportedDatum e).2.1]
  have hle : roots (CommGroupScheme.groupHom e.hom ≫ q.inclusion) ⊆ roots p.inclusion := by
    rw [← he]
    exact roots_subset_comp j _
  ext χ
  constructor
  · intro hχ
    have ha := hle hχ
    rw [← p.isRootDatum.2.1] at ha
    obtain ⟨a, rfl⟩ := ha
    rw [← L.root a] at hχ ⊢
    have hr : L.weight (D.datum.root (L.index a)) ∈ roots p.inclusion := hle hχ
    have hS := (hs _).mp ((root_iff_mem_range he hr (hw (L.index a)) (hn _)).mp hχ)
    exact ⟨⟨_, hS⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    have hr : L.weight (D.datum.root a) ∈ roots p.inclusion := by
      rw [← p.isRootDatum.2.1]
      refine ⟨L.index.symm (Set.inclusion sub a), ?_⟩
      rw [← L.root, Equiv.apply_symm_apply]
    exact (root_iff_mem_range he hr (hw (Set.inclusion sub a)) (hn _)).mpr
      ((hs _).mpr a.property)

/-- Restrict integral characters, roots and coroot pairings to a given split
subgroup using only the inherited torus and the image test on the Lie algebra. -/
def ofRootImage (L : LeviCoordinates p D R)
    (he : (CommGroupScheme.groupHom e.hom ≫ q.inclusion) ≫ j = p.inclusion)
    (hw : ∀ a : R, raw a ∈ weightSpace p.inclusion (L.weight (D.datum.root a)))
    (hn : ∀ a : R, raw a ≠ 0) (sub : S ⊆ R)
    (hs : ∀ a : R, raw a ∈ LinearMap.range (Lie.targetMapLinear j K) ↔ a.val ∈ S) :
    LeviCoordinates q D S := by
  let Q := torusTransportRootDatum e.symm q.rootDatum
  let w : S → characterLattice p.torus := fun a => L.weight (D.datum.root a)
  have hi : Function.Injective w := fun _ _ h =>
    Subtype.ext (D.datum.root.injective (L.weight.injective h))
  let E : Set.range Q.root ≃ Set.range w := Equiv.subtypeEquivRight fun χ =>
    Set.ext_iff.mp (L.range_subgroup_roots he hw hn sub hs) χ
  let b : q.rootIndex ≃ S := (Equiv.ofInjective Q.root Q.root.injective).trans
    (E.trans (Equiv.ofInjective w hi).symm)
  have hb (a : q.rootIndex) : w (b a) = Q.root a := by
    exact congrArg Subtype.val ((Equiv.ofInjective w hi).apply_symm_apply
      (E (Equiv.ofInjective Q.root Q.root.injective a)))
  refine ⟨L.weight.trans (characterLattice.congr e).toIntLinearEquiv, b, ?_, ?_⟩
  · intro a
    change characterLattice.congr e (w (b a)) = _
    rw [hb]
    change e.inv ≫ e.hom ≫ q.rootDatum.root a = q.rootDatum.root a
    rw [Iso.inv_hom_id_assoc]
  · intro a χ
    let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
    have := p.isConnectedReductive.smooth
    let : Finite (weylImage p.inclusion) := splitTorusWeylImageFinite K G p.torus
      p.isSplitTorus p.inclusion p.isMaximalTorus.2.1
    let c := L.index.symm (Set.inclusion sub (b a))
    have hc : p.rootDatum.root c = Q.root a := by
      rw [← L.root, show L.index c = Set.inclusion sub (b a) from L.index.apply_symm_apply _]
      exact hb a
    have hcor := p.isRootDatum.coroot_eq_of_comp_of_finite_weylImage p.inclusion _ j he
      (transportedDatum e) hc
    have hh := L.pairing c χ
    rw [show L.index c = Set.inclusion sub (b a) from L.index.apply_symm_apply _, hcor,
      p.isRootDatum.1, ← (transportedDatum e).1] at hh
    have hχ : characterLattice.congr e.symm (characterLattice.congr e (L.weight χ)) =
        L.weight χ := by
      change e.hom ≫ e.inv ≫ L.weight χ = L.weight χ
      rw [Iso.hom_inv_id_assoc]
    have ht := torusTransportRootDatum_pairing e.symm q.rootDatum
      (characterLattice.congr e (L.weight χ)) (q.rootDatum.coroot a)
    rw [hχ] at ht
    exact ht.symm.trans hh

theorem ofRootImage_weight (χ : D.X) :
    (L.ofRootImage he hw hn sub hs).weight χ = e.inv ≫ L.weight χ := rfl

end Langlands.Endoscopy.Weighted.LeviCoordinates
