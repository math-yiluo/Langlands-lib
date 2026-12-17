import Langlands.AlgebraicGeometry.StratifiedMonodromyGeometry
import Langlands.AlgebraicGeometry.SectionComponentBaseChange
import Langlands.AlgebraicGeometry.SectionComponentOpennessProof
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.AlgebraicGeometry.EtaleInertiaTest
import Langlands.AlgebraicGeometry.StratifiedMonodromyConstancy
import Langlands.Topology.FrontierStratificationProof

/-! # Comparing sections of the smooth family on the regular open -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace

universe u v
namespace Langlands.AlgebraicGeometry.StratifiedMonodromy
open SectionComponent

variable {X Y Z S A B T N : Scheme.{u}} {k : Type u} [Field k]

lemma cc_irreducible (f : X ⟶ S) [Smooth f] [IsProper f] (s : S) (x : f.fiber s) :
    connectedComponent x = irreducibleComponent x := by
  have aux {K : Type u} [Field K] (t : Spec (.of K) ⟶ S) : IsNormal (pullback f t) ∧
      IsNoetherian (pullback f t) :=
    ⟨isNormal_of_isRegular _ (isRegular_of_smooth_over_field (pullback.snd f t)),
      stacks_isNoetherian_of_locallyOfFiniteType (pullback.snd f t)⟩
  have : IsNormal (f.fiber s) := (aux (S.fromSpecResidueField s)).1
  have : IsNoetherian (f.fiber s) := (aux (S.fromSpecResidueField s)).2
  have hc : IsClopen (irreducibleComponent x) :=
    ⟨isClosed_irreducibleComponent, isOpen_irreducibleComponent_of_stalk_isDomain
      (X := f.fiber s) (fun _ => inferInstance) ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩⟩
  exact Set.Subset.antisymm (hc.connectedComponent_subset mem_irreducibleComponent)
    irreducibleComponent_subset_connectedComponent

lemma component_of_preconnected (f : X ⟶ S) (e : S ⟶ X) (he : e ≫ f = 𝟙 _)
    {s : S} {C : Set X} (hc : _root_.IsPreconnected C) (h : ∀ x ∈ C, f x = s) (hm : e s ∈ C) :
    C ⊆ componentSet f e he := by
  have hr : C ⊆ Set.range (f.fiberι s) := by rw [f.range_fiberι]; exact fun x hx => h x hx
  have hc' : _root_.IsPreconnected (f.fiberι s ⁻¹' C) := by
    rw [← (f.fiberι s).isEmbedding.isInducing.isPreconnected_image,
      Set.image_preimage_eq_of_subset hr]
    exact hc
  have hm' : fiberPoint f e he s ∈ f.fiberι s ⁻¹' C := by
    rw [Set.mem_preimage, fiberι_fiberPoint]; exact hm
  intro x hx
  obtain ⟨z, rfl⟩ := hr hx
  exact ⟨s, z, hc'.subset_connectedComponent hm' hx, rfl⟩

lemma open_component (f : X ⟶ S) [Smooth f] [IsProper f] (e : S ⟶ X) (he : e ≫ f = 𝟙 _)
    (j : Y ⟶ X) [IsOpenImmersion j] (e' : S ⟶ Y) (h : e' ≫ j = e)
    (he' : e' ≫ j ≫ f = 𝟙 _) :
    j ⁻¹' componentSet f e he = componentSet (j ≫ f) e' he' := by
  apply Set.Subset.antisymm
  · rintro y ⟨s, z, hz, hy⟩
    let C := connectedComponent (fiberPoint f e he s)
    have hc : IsPreirreducible (f.fiberι s '' C) := by
      unfold C
      rw [cc_irreducible f s]
      exact isIrreducible_irreducibleComponent.2.image _ (f.fiberι s).continuous.continuousOn
    apply component_of_preconnected (j ≫ f) e' he' (hc.preimage j.isOpenEmbedding).isPreconnected
      (C := j ⁻¹' (f.fiberι s '' C)) (s := s) _ _ (show j y ∈ f.fiberι s '' C from ⟨z, hz, hy⟩)
    · rintro x ⟨w, _, hw⟩
      change f (j x) = s
      rw [← hw, structure_fiberι]
    · change (e' ≫ j) s ∈ f.fiberι s '' C
      rw [h]; exact ⟨_, mem_connectedComponent, fiberι_fiberPoint f e he s⟩
  · exact Set.image_subset_iff.mp (image_componentSet_subset (he := he) (he' := he') j (𝟙 S)
      (by simp) (by simpa using h))

lemma closed_component (f : X ⟶ S) [Smooth f] [IsProper f] (e : S ⟶ X) (he : e ≫ f = 𝟙 _) :
    IsClosed (componentSet f e he) := by
  let q := f.toNormalization
  let r := f.fromNormalization
  have hqr : q ≫ r = f := f.toNormalization_fromNormalization
  have hq (x : X) : r (q x) = f x := congrArg (fun m : X ⟶ S => m x) hqr
  have : GeometricallyConnected q :=
    Stacks.SteinFactorization.geometricallyConnected_toNormalization_of_isProper f
  have : IsClosedImmersion ((e ≫ q) ≫ r) := by rw [Category.assoc, hqr, he]; infer_instance
  have : IsClosedImmersion (e ≫ q) := IsClosedImmersion.of_comp _ r
  suffices componentSet f e he = q ⁻¹' Set.range (e ≫ q) by
    rw [this]; exact (e ≫ q).isClosedEmbedding.isClosed_range.preimage q.continuous
  apply Set.Subset.antisymm
  · rintro _ ⟨s, z, hz, rfl⟩
    let C : irreducibleComponents (f.fiber s) := ⟨irreducibleComponent (fiberPoint f e he s),
      irreducibleComponent_mem_irreducibleComponents _⟩
    let η := (genericPoints.ofComponent C).val
    have ha (w : f.fiber s) (hw : w ∈ C.val) : q (f.fiberι s η) = q (f.fiberι s w) := by
      apply eq_of_specializes_of_base_eq_of_isIntegralHom r
      · exact (((genericPoints.isGenericPoint_ofComponent C).specializes hw).map
          (f.fiberι s).continuous).map q.continuous
      · rw [hq, hq, structure_fiberι, structure_fiberι]
    have hz' : z ∈ C.val := by rw [cc_irreducible f s] at hz; exact hz
    refine ⟨s, ?_⟩
    change q (e s) = _
    rw [← fiberι_fiberPoint f e he s]
    exact (ha _ mem_irreducibleComponent).symm.trans (ha z hz')
  · rintro x ⟨s, hx⟩
    apply component_of_preconnected f e he (q.isConnected_preimage_singleton (q (e s))).2
      (C := q ⁻¹' {q (e s)}) (s := s) _ rfl (show q x = q (e s) from hx.symm)
    intro z hz
    rw [← hq, show q z = q (e s) from hz, hq, ← Scheme.Hom.comp_apply, he]
    rfl


lemma component_field (f : X ⟶ Spec (.of k)) (e : Spec (.of k) ⟶ X) (he : e ≫ f = 𝟙 _) :
    componentSet f e he = connectedComponent (e (IsLocalRing.closedPoint k)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, z, hz, rfl⟩
    have h := (f.fiberι s).continuous.mapsTo_connectedComponent _ hz
    rwa [fiberι_fiberPoint, congrArg e (Subsingleton.elim s (IsLocalRing.closedPoint k))] at h
  · exact component_of_preconnected f e he isPreconnected_connectedComponent
      (fun _ _ => Subsingleton.elim _ _) mem_connectedComponent

lemma component_compare {g : Y ⟶ A} [LocallyOfFiniteType g] {u : A ⟶ Y} {hu : u ≫ g = 𝟙 _}
    {f : X ⟶ S} [Smooth f] [IsProper f] {e : S ⟶ X} {he : e ≫ f = 𝟙 _}
    (j : Z ⟶ X) [IsOpenImmersion j] {a : Z ⟶ Y} {p : S ⟶ A} (sq : IsPullback a (j ≫ f) g p)
    {e' : S ⟶ Z} (h : e' ≫ j = e) (h' : e' ≫ a = p ≫ u) :
    j ⁻¹' componentSet f e he = a ⁻¹' componentSet g u hu := by
  have hh : e' ≫ j ≫ f = 𝟙 _ := by rw [← Category.assoc, h, he]
  rw [open_component f e he j e' h hh,
    preimage_componentSet_of_isPullback_locallyOfFiniteType (he' := hh) sq h']



lemma propagate {p : N ⟶ A} (R : RadicialStratification p) {U : Set A} (ho : IsOpen U)
    (hc : IsClosed (p ⁻¹' U)) {n m : N} (h : R.strata.label (p n) ≤ R.strata.label (p m))
    (hn : p n ∈ U) : p m ∈ U := by
  let i := R.strata.label (p m)
  have hn' : p n ∈ closure {z | R.strata.label z = i} := by rw [R.strata.frontier]; exact h
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp hn' U ho hn
  have := R.surjective i
  have := connectedSpace_pullback_inclusion R i
  let l := pullback.fst p (R.inclusion i)
  have hl : m ∈ Set.range l := by
    unfold l
    rw [Scheme.Pullback.range_fst, R.range_eq]; exact rfl
  obtain ⟨w, hw⟩ := hl
  rw [← R.range_eq i] at hz'
  obtain ⟨t, rfl⟩ := hz'
  obtain ⟨v, hv⟩ := (pullback.snd p (R.inclusion i)).surjective t
  have hv' : p (l v) ∈ U := by
    change (l ≫ p) v ∈ U
    rw [show l ≫ p = _ from pullback.condition, Scheme.Hom.comp_apply, hv]
    exact hz
  have hu : IsClopen (l ⁻¹' (p ⁻¹' U)) :=
    ⟨hc.preimage l.continuous, (ho.preimage p.continuous).preimage l.continuous⟩
  rw [← hw]
  exact hu.connectedComponent_subset (show v ∈ l ⁻¹' (p ⁻¹' U) from hv')
    (show w ∈ connectedComponent v by simp)

lemma component_mono {g : Y ⟶ A} [Smooth g] [QuasiCompact g] [QuasiSeparated g]
    {u : A ⟶ Y} (hu : u ≫ g = 𝟙 _) {v : A ⟶ Y}
    {f : X ⟶ N} [Smooth f] [IsProper f] {e d : N ⟶ X} {he : e ≫ f = 𝟙 _}
    (j : Z ⟶ X) [IsOpenImmersion j] {a : Z ⟶ Y} {p : N ⟶ A} (sq : IsPullback a (j ≫ f) g p)
    {e' d' : N ⟶ Z} (h : e' ≫ j = e) (h' : e' ≫ a = p ≫ u)
    (hd : d' ≫ j = d) (hd' : d' ≫ a = p ≫ v)
    (R : RadicialStratification p) {n m : N} (hle : R.strata.label (p n) ≤ R.strata.label (p m))
    (hn : d n ∈ componentSet f e he) : d m ∈ componentSet f e he := by
  have eq : p ⁻¹' (v ⁻¹' componentSet g u hu) = d ⁻¹' componentSet f e he := by
    change (p ≫ v) ⁻¹' componentSet g u hu = _
    rw [← hd', ← hd]
    change d' ⁻¹' (a ⁻¹' componentSet g u hu) = d' ⁻¹' (j ⁻¹' componentSet f e he)
    rw [component_compare (he := he) (hu := hu) j sq h h']
  have ho := (flatFinitePresentationOpenness _ _ g u hu inferInstance inferInstance
    inferInstance inferInstance (SmoothReducedProof.geometricallyReduced_of_smooth g)).preimage
      v.continuous
  have hc := (closed_component f e he).preimage d.continuous
  rw [← eq] at hc
  have hn' : n ∈ d ⁻¹' componentSet f e he := hn
  change m ∈ d ⁻¹' componentSet f e he
  rw [← eq] at hn' ⊢
  exact propagate R ho hc hle hn'

end Langlands.AlgebraicGeometry.StratifiedMonodromy


