import Langlands.AlgebraicGeometry.NormalizationMonodromy
import Langlands.AlgebraicGeometry.TameFixedLocusProof
import Langlands.AlgebraicGeometry.SchemeGeometricComponentCountStatement
import Langlands.AlgebraicGeometry.SectionComponentOpennessProof
import Langlands.AlgebraicGeometry.SectionComponentBaseChange
import Langlands.AlgebraicGeometry.SmoothGeometricallyReducedProof
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.ConnectedFibres
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import StacksFrontier.Topology.Dimension.DimensionLEOne
import StacksFrontier.Topology.Spectral.ConstructiblyClosedStable
import StacksFrontier.Topology.Spectral.ProfiniteCharacterization

/-! # Constancy of the marked component, stabilizer and inertia -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

universe u v

namespace Langlands.AlgebraicGeometry

namespace SectionComponent

variable {Z S : Scheme.{u}} (p : Z ⟶ S) (b : S ⟶ Z) (hb : b ≫ p = 𝟙 S)

/-- A preconnected subset of a single fibre containing the section lies in the
union of the selected components. -/
lemma subset_componentSet_of_isPreconnected {C : Set Z} (hc : _root_.IsPreconnected C) (s : S)
    (hs : b s ∈ C) (hf : C ⊆ p ⁻¹' {s}) : C ⊆ componentSet p b hb := by
  have hr : C ⊆ Set.range (p.fiberι s) := by rwa [Scheme.Hom.range_fiberι]
  have hc' : _root_.IsPreconnected (p.fiberι s ⁻¹' C) := by
    rw [← (p.fiberι s).isEmbedding.isInducing.isPreconnected_image,
      Set.image_preimage_eq_of_subset hr]
    exact hc
  have hpt : fiberPoint p b hb s ∈ p.fiberι s ⁻¹' C := by
    rwa [Set.mem_preimage, fiberι_fiberPoint]
  intro z hz
  obtain ⟨x, rfl⟩ := hr hz
  exact (fiberι_mem_componentSet_iff p b hb s x).2 (hc'.subset_connectedComponent hpt hz)

private lemma integral_fiber_totallyDisconnected [IsIntegralHom p] (s : S) :
    TotallyDisconnectedSpace (p.fiber s) := by
  let : IsIntegralHom (p.fiberToSpecResidueField s) :=
    MorphismProperty.pullback_snd p (S.fromSpecResidueField s) inferInstance
  have hdim : topologicalKrullDim (p.fiber s) ≤ 0 :=
    (topologicalKrullDim_le_of_isIntegralHom (p.fiberToSpecResidueField s)).trans
      (topologicalKrullDim_zero_of_discreteTopology _)
  let : IsAffine (p.fiber s) := isAffine_of_isAffineHom (p.fiberToSpecResidueField s)
  let : SpectralSpace (p.fiber s) := {}
  apply totallyDisconnectedSpace_of_qcOpen_isClosed
  intro U ho hc
  apply isClosed_of_isClosed_constructibleTopology_of_stableUnderSpecialization
  · exact (hc.isClopen_constructibleTopology ho).1
  · intro x y hxy hx
    rwa [← Stacks.Topology.Dimension.eq_of_specializes_of_topologicalKrullDim_le_zero hdim hxy]

/-- The union of the selected components in a proper family is closed. -/
lemma isClosed_componentSet_of_isProper [IsProper p] : IsClosed (componentSet p b hb) := by
  let a := b ≫ p.toNormalization
  have ha : a ≫ p.fromNormalization = 𝟙 S := by simp [a, hb]
  have heq : componentSet p b hb = p.toNormalization ⁻¹' Set.range a := by
    apply Set.Subset.antisymm
    · intro z hz
      have h := image_componentSet_subset (f := p.fromNormalization) (e := a) (he := ha)
        (f' := p) (e' := b) (he' := hb) p.toNormalization (𝟙 S)
        (by simp) (by simp [a]) (Set.mem_image_of_mem _ hz)
      obtain ⟨s, x, hx, he⟩ := h
      let := integral_fiber_totallyDisconnected p.fromNormalization s
      rw [connectedComponent_eq_singleton, Set.mem_singleton_iff] at hx
      subst x
      rw [fiberι_fiberPoint] at he
      exact ⟨s, he⟩
    · rintro z ⟨s, hs⟩
      let := Stacks.SteinFactorization.geometricallyConnected_toNormalization_of_isProper p
      refine subset_componentSet_of_isPreconnected p b hb
        (p.toNormalization.isConnected_preimage_singleton (a s)).isPreconnected s rfl ?_ hs.symm
      intro x hx
      change p.toNormalization x = a s at hx
      change p x = s
      rw [← p.toNormalization_fromNormalization, Scheme.Hom.comp_apply, hx,
        ← Scheme.Hom.comp_apply, ha]
      rfl
  have : IsClosedImmersion (a ≫ p.fromNormalization) := by rw [ha]; infer_instance
  have : IsClosedImmersion a := IsClosedImmersion.of_comp a p.fromNormalization
  rw [heq]
  exact a.isClosedEmbedding.isClosed_range.preimage p.toNormalization.continuous

/-- On a one-point base the union is a single component. -/
lemma componentSet_eq_connectedComponent [Subsingleton S] (s : S) :
    componentSet p b hb = connectedComponent (b s) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, x, hx, rfl⟩
    have h := (p.fiberι t).continuous.mapsTo_connectedComponent (fiberPoint p b hb t) hx
    rwa [fiberι_fiberPoint, congrArg b (Subsingleton.elim t s)] at h
  · exact subset_componentSet_of_isPreconnected p b hb isPreconnected_connectedComponent s
      mem_connectedComponent (fun _ _ => Subsingleton.elim _ _)

/-- The selected union restricts to the component of the mark over any field. -/
lemma preimage_componentSet_field [LocallyOfFiniteType p] {Ω : Type u} [Field Ω]
    (s : Spec (CommRingCat.of Ω) ⟶ S) :
    pullback.fst p s ⁻¹' componentSet p b hb = connectedComponent (geometricFiberMark p b hb s) := by
  rw [preimage_componentSet_of_isPullback_locallyOfFiniteType (he := hb)
    (he' := baseChangeSection_snd p b hb s) (.of_hasPullback p s) (baseChangeSection_fst p b hb s)]
  exact componentSet_eq_connectedComponent (pullback.snd p s) (baseChangeSection p b hb s)
    (baseChangeSection_snd p b hb s) (IsLocalRing.closedPoint Ω)

/-- In a smooth proper family, the selected components form a clopen. -/
lemma isClopen_componentSet_of_smooth_isProper [Smooth p] [IsProper p] :
    IsClopen (componentSet p b hb) :=
  ⟨isClosed_componentSet_of_isProper p b hb,
    flatFinitePresentationOpenness Z S p b hb inferInstance inferInstance inferInstance
      inferInstance (smoothGeometricallyReduced Z S p inferInstance)⟩

end SectionComponent

open SectionComponent SchemeFiberGeometry

variable {Z S : Scheme.{u}} {G : Type v} [Group G] (p : Z ⟶ S)
  (ρ : G →* Aut (Over.mk p)) (b : S ⟶ Z) (hb : b ≫ p = 𝟙 S)
  {Ω : Type u} [Field Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)

@[reassoc]
lemma geometricFiberAction_fst (g : G) :
    (geometricFiberAction p ρ s g).asIso.hom ≫ pullback.fst p s =
      pullback.fst p s ≫ (ρ g).asIso.hom.left :=
  pullback.lift_fst _ _ _

@[reassoc]
lemma geometricFiberAction_snd (g : G) :
    (geometricFiberAction p ρ s g).asIso.hom ≫ pullback.snd p s = pullback.snd p s :=
  pullback.lift_snd _ _ _

lemma geometricFiberMark_fst :
    pullback.fst p s (geometricFiberMark p b hb s) = b (s (IsLocalRing.closedPoint Ω)) := by
  change (baseChangeSection p b hb s ≫ pullback.fst p s) (IsLocalRing.closedPoint Ω) = _
  rw [baseChangeSection_fst, Scheme.Hom.comp_apply]

section

variable [ConnectedSpace S] [IsProper p] [Smooth p]

/-- Stabilization can be tested by the translated section on the whole base. -/
lemma mem_geometricFiberStabilizer_iff (g : G) :
    g ∈ componentStabilizer (geometricFiberAction p ρ s) (geometricFiberMark p b hb s) ↔
      Set.range (b ≫ (ρ g).asIso.hom.left) ⊆ componentSet p b hb := by
  change (geometricFiberAction p ρ s g).asIso.hom (geometricFiberMark p b hb s) ∈
    connectedComponent (geometricFiberMark p b hb s) ↔ _
  rw [← preimage_componentSet_field p b hb, Set.mem_preimage, ← Scheme.Hom.comp_apply,
    geometricFiberAction_fst, Scheme.Hom.comp_apply, geometricFiberMark_fst]
  let t := b ≫ (ρ g).asIso.hom.left
  change t (s (IsLocalRing.closedPoint Ω)) ∈ componentSet p b hb ↔ _
  constructor
  · intro h
    have hc := (isClopen_componentSet_of_smooth_isProper p b hb).preimage t.continuous
    have hu := hc.eq_univ ⟨s (IsLocalRing.closedPoint Ω), h⟩
    rintro _ ⟨x, rfl⟩
    exact (Set.eq_univ_iff_forall.mp hu) x
  · exact fun h => h (Set.mem_range_self _)

end

section

variable [LocallyOfFiniteType p]

/-- Projection takes a geometric fixed point of the fibre into the selected locus. -/
private lemma global_fixed_of_fiber (g : G)
    (h : HasGeometricFixedPointIn (geometricFiberAction p ρ s g).asIso.hom
      (connectedComponent (geometricFiberMark p b hb s))) :
    HasGeometricFixedPointIn (ρ g).asIso.hom.left (componentSet p b hb) := by
  obtain ⟨K, _, _, y, hy, hr⟩ := h
  refine ⟨K, inferInstance, inferInstance, y ≫ pullback.fst p s, ?_, ?_⟩
  · rw [Category.assoc, ← geometricFiberAction_fst, ← Category.assoc, hy]
  · rw [← preimage_componentSet_field p b hb] at hr
    rintro _ ⟨x, rfl⟩
    exact hr (Set.mem_range_self x)

/-- A geometric fixed point over a point in the image of the selected part of the
relative equalizer can be chosen after extending the field of the fibre. -/
private lemma fiber_fixed_of_equalizer_point (g : G) (E : Over S) (j : E ⟶ Over.mk p)
    (hj : j.left ≫ (ρ g).asIso.hom.left = j.left)
    (he : s (IsLocalRing.closedPoint Ω) ∈ E.hom '' (j.left ⁻¹' componentSet p b hb)) :
    HasGeometricFixedPointIn (geometricFiberAction p ρ s g).asIso.hom
      (connectedComponent (geometricFiberMark p b hb s)) := by
  obtain ⟨x, hx, hs⟩ := he
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := E.hom) (g := s) x (IsLocalRing.closedPoint Ω) hs
  let a := componentCountGeometricPoint z
  let t : pullback E.hom s ⟶ pullback p s :=
    pullback.lift (pullback.fst E.hom s ≫ j.left) (pullback.snd E.hom s)
      (by rw [Category.assoc, show j.left ≫ p = E.hom from Over.w j, pullback.condition])
  refine ⟨AlgebraicClosure ((pullback E.hom s).residueField z), inferInstance, inferInstance,
    a ≫ t, ?_, ?_⟩
  · apply pullback.hom_ext
    · simp only [Category.assoc, geometricFiberAction_fst, t, pullback.lift_fst_assoc,
        pullback.lift_fst, hj]
    · simp only [Category.assoc, geometricFiberAction_snd]
  · rw [← preimage_componentSet_field p b hb]
    rintro _ ⟨w, rfl⟩
    change (a ≫ t ≫ pullback.fst p s) w ∈ componentSet p b hb
    have haw : a w = z := Scheme.fromSpecResidueField_apply z _
    simp only [t, pullback.lift_fst, Scheme.Hom.comp_apply, haw, hz]
    exact hx

end

variable [ConnectedSpace S] [IsProper p] [Smooth p]

/-- A fixed point in the selected locus gives a fixed point in every selected
fibre component, using smoothness and properness of the equalizer. -/
private lemma fiber_fixed_of_global (g : G)
    (hE : Smooth (equalizer (ρ g).asIso.hom (𝟙 (Over.mk p))).hom)
    (hP : IsProper (equalizer (ρ g).asIso.hom (𝟙 (Over.mk p))).hom)
    (h : HasGeometricFixedPointIn (ρ g).asIso.hom.left (componentSet p b hb)) :
    HasGeometricFixedPointIn (geometricFiberAction p ρ s g).asIso.hom
      (connectedComponent (geometricFiberMark p b hb s)) := by
  let E := equalizer (ρ g).asIso.hom (𝟙 (Over.mk p))
  let j : E ⟶ Over.mk p := equalizer.ι _ _
  have hj : j.left ≫ (ρ g).asIso.hom.left = j.left :=
    congrArg (fun f : E ⟶ Over.mk p => f.left) (equalizer.condition (ρ g).asIso.hom (𝟙 _)
      |>.trans (Category.comp_id _))
  have hv := (isClopen_componentSet_of_smooth_isProper p b hb).preimage j.left.continuous
  have hc : IsClopen (E.hom '' (j.left ⁻¹' componentSet p b hb)) :=
    ⟨E.hom.isClosedMap _ hv.isClosed, E.hom.isOpenMap _ hv.isOpen⟩
  refine fiber_fixed_of_equalizer_point p ρ b hb s g E j hj ?_
  suffices hn : (j.left ⁻¹' componentSet p b hb).Nonempty by
    rw [hc.eq_univ (hn.image E.hom)]
    exact Set.mem_univ _
  obtain ⟨K, _, _, y, hy, hr⟩ := h
  let t : Over.mk (y ≫ p) ⟶ Over.mk p := Over.homMk y rfl
  have ht : t ≫ (ρ g).asIso.hom = t ≫ 𝟙 _ := by
    rw [Category.comp_id]
    exact Over.OverMorphism.ext hy
  let l : Over.mk (y ≫ p) ⟶ E := equalizer.lift t ht
  have hl : l.left ≫ j.left = y := congrArg
    (fun f : Over.mk (y ≫ p) ⟶ Over.mk p => f.left) (equalizer.lift_ι t ht)
  refine ⟨l.left (IsLocalRing.closedPoint K), ?_⟩
  rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, hl]
  exact hr (Set.mem_range_self _)

variable (htame : ∀ g : G, HasGeometricFixedPointIn (ρ g).asIso.hom.left Set.univ →
    ∃ n : ℕ, 0 < n ∧ g ^ n = 1 ∧ IsUnit (n : Γ(S, ⊤)))

include htame in
private lemma geometricFiber_fixed_iff (g : G) :
    HasGeometricFixedPointIn (geometricFiberAction p ρ s g).asIso.hom
      (connectedComponent (geometricFiberMark p b hb s)) ↔
    HasGeometricFixedPointIn (ρ g).asIso.hom.left (componentSet p b hb) := by
  refine ⟨global_fixed_of_fiber p ρ b hb s g, fun h => ?_⟩
  have hglobal : HasGeometricFixedPointIn (ρ g).asIso.hom.left Set.univ := by
    obtain ⟨K, _, _, y, hy, _⟩ := h
    exact ⟨K, inferInstance, inferInstance, y, hy, Set.subset_univ _⟩
  obtain ⟨n, hn, hg, hu⟩ := htame g hglobal
  have hσ : ρ g ^ n = 1 := by rw [← map_pow, hg, map_one]
  obtain ⟨hE, hP, -⟩ := @tameFixedLocus S (Over.mk p)
    (inferInstanceAs (Smooth p)) (inferInstanceAs (IsProper p)) (ρ g) n hn hσ hu
  exact fiber_fixed_of_global p ρ b hb s g hE hP h

include htame in
/-- Comparison of the two subgroups at arbitrary field-valued points. -/
lemma fiberMonodromyPair_eq_of_tame
    {K : Type u} [Field K] (t : Spec (CommRingCat.of K) ⟶ S) :
    fiberMonodromyPair p ρ b hb s = fiberMonodromyPair p ρ b hb t := by
  apply Prod.ext
  · change componentInertia _ _ = componentInertia _ _
    unfold componentInertia
    apply congrArg Subgroup.closure
    ext g
    simp only [Set.mem_ofPred_eq, mem_geometricFiberStabilizer_iff,
      geometricFiber_fixed_iff p ρ b hb _ htame]
  · change componentStabilizer _ _ = componentStabilizer _ _
    ext g
    simp only [mem_geometricFiberStabilizer_iff]

/-- The marked component is clopen in the simultaneous normalization, and its inertia
and stabilizer are independent of the geometric point of the connected base. -/
theorem normalizationMonodromy : NormalizationMonodromyStatement.{u,v} := by
  intro S Y Z hS y ξ _ hξ G _ ρ b hb htame
  let p := ξ ≫ y
  have : IsProper p := hξ.2.2.1
  have : Smooth p := hξ.2.2.2.1
  have hc := isClopen_componentSet_of_smooth_isProper p b hb
  let t := componentCountGeometricPoint (Classical.arbitrary (↥S))
  let m := fiberMonodromyPair p ρ b hb t
  refine ⟨⟨componentSet p b hb, hc.isOpen⟩, m.1, m.2, hc.isClosed, ?_⟩
  intro Ω _ _ s
  exact ⟨preimage_componentSet_field p b hb s,
    fiberMonodromyPair_eq_of_tame p ρ b hb s htame t⟩

end Langlands.AlgebraicGeometry
