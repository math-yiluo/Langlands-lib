import Langlands.Global.HermitianFrameSplitting
import Langlands.Global.HermitianFrameProduct

/-! # Restricting a frame action and its Haar invariance -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal

namespace Langlands.Global.WeilSiegel

section General
variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] {σ : AlgebraInvolution R D} {a t : D}
local notation "V" => (D × D × D)

/-- A transformation fixing the first coordinate and acting on the plane
by a right linear equivalence, expressed in splitting coordinates. -/
structure IsFrameRestriction (e G : V ≃ₗ[R] V) (g : (D × D) ≃ₗ[R] (D × D)) : Prop where
  apply : ∀ x : V, G (e x) = e (x.1, g x.2)
  right : ∀ x d, g (columnRight x d) = columnRight (g x) d

theorem IsFrameSplitting.restrict {m : V} {e : V ≃ₗ[R] V} (h : IsFrameSplitting σ a t m e)
    (ha : IsUnit a) (ht : IsUnit t) (G : frameUnitary σ a) (hm : G.val m = m) :
    ∃ g, IsFrameRestriction e G.val g := by
  let F := (e.trans G.val).trans e.symm
  have he (x : V) : e (F x) = G.val (e x) := by simp [F]
  have h1 (x : V) : (F x).1 = x.1 := by
    apply ht.mul_left_cancel
    rw [← h.pair, he, ← h.pair]
    calc
      _ = framePair σ a (G.val m) (G.val (e x)) := by rw [hm]
      _ = _ := G.property _ _
  let f : (D × D) →ₗ[R] (D × D) :=
    (LinearMap.snd R D (D × D)).comp (F.toLinearMap.comp (LinearMap.inr R D (D × D)))
  have hf (x : D × D) : F (0,x) = (0,f x) := Prod.ext (h1 (0,x)) rfl
  have hx (x : V) : G.val (e x) = e (x.1,f x.2) := by
    rw [h.decompose x,map_add,frameUnitary_right σ a ha,hm, ← he,hf,h.decompose (x.1,f x.2)]
  have hi : Function.Injective f := by
    intro x y hxy
    have hp : F (0,x) = F (0,y) := by rw [hf,hf,hxy]
    exact congrArg Prod.snd (F.injective hp)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨y,hy⟩ := F.surjective (0,x)
    have hp := he y
    rw [hy,hx] at hp
    exact ⟨y.2,congrArg Prod.snd (e.injective hp.symm)⟩
  refine ⟨LinearEquiv.ofBijective f ⟨hi,hs⟩,hx,?_⟩
  intro x d
  have hp := congrArg G.val (h.plane_right x d)
  rw [hx,frameUnitary_right σ a ha,hx] at hp
  change e (0,f (columnRight x d)) = frameRight d (e (0,f x)) at hp
  rw [← h.plane_right] at hp
  exact congrArg Prod.snd (e.injective hp)

theorem IsFrameRestriction.isometry {e : V ≃ₗ[R] V} {G : frameUnitary σ a}
    {g : (D × D) ≃ₗ[R] (D × D)} (h : IsFrameRestriction e G.val g) (x y : D × D) :
    framePlanePair σ a e (g x) (g y) = framePlanePair σ a e x y := by
  have hp := G.property (e (0,x)) (e (0,y))
  rw [h.apply,h.apply] at hp
  exact hp

end General

section Measure
variable {U W Z : Type} [AddCommGroup U] [AddCommGroup W] [AddCommGroup Z]
    [TopologicalSpace U] [TopologicalSpace W] [TopologicalSpace Z]
    [IsTopologicalAddGroup U] [IsTopologicalAddGroup W] [IsTopologicalAddGroup Z]
    [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace Z]
    [BorelSpace U] [BorelSpace W] [BorelSpace Z]
    [SecondCountableTopology U] [SecondCountableTopology W]
    [T2Space U] [T2Space W]
    [LocallyCompactSpace U] [LocallyCompactSpace W]

/-- A Haar preserving transformation in product coordinates that fixes the
second factor preserves any additive Haar measure on the first. -/
theorem measurePreserving_first_of_split (du : Measure U) (dz : Measure Z)
    [du.IsAddHaarMeasure] [dz.IsAddHaarMeasure] (e : Z ≃ₜ+ (U × W)) {T : Z → Z} {g : U → U}
    (hT : MeasurePreserving T dz dz) (hg : Measurable g)
    (he : ∀ z, e (T z) = (g (e z).1,(e z).2)) : MeasurePreserving g du du := by
  have : (dz.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map dz
  obtain ⟨dw,hdw,hd⟩ := exists_addHaar_prod_right du (dz.map e)
  let K : TopologicalSpace.PositiveCompacts W := Classical.arbitrary _
  have hk : dw (K : Set W) ≠ 0 := (measure_pos_of_nonempty_interior dw K.interior_nonempty).ne'
  have hm : MeasurableSet (K : Set W) := K.isCompact.measurableSet
  refine ⟨hg,?_⟩
  ext s hs
  rw [Measure.map_apply hg hs]
  apply (ENNReal.mul_left_inj hk K.isCompact.measure_lt_top.ne).mp
  have hme : Measurable e := e.continuous.measurable
  rw [← Measure.prod_prod,← Measure.prod_prod,hd, Measure.map_apply hme
    ((hg hs).prod hm), Measure.map_apply hme (hs.prod hm)]
  have hp : e ⁻¹' ((g ⁻¹' s) ×ˢ (K : Set W)) = T ⁻¹' (e ⁻¹' (s ×ˢ (K : Set W))) := by
    ext z
    simp [he]
  rw [hp,hT.measure_preimage (hme (hs.prod hm)).nullMeasurableSet]

end Measure

section Coordinates
variable {R S D F : Type} [CommRing R] [CommRing S] [Ring D] [Ring F]
    [Algebra R D] [Algebra S F] [TopologicalSpace R] [TopologicalSpace S]
    [TopologicalSpace D] [TopologicalSpace F]
    [IsTopologicalAddGroup D] [IsTopologicalAddGroup F]
    [IsModuleTopology R D] [IsModuleTopology S F]
local notation "V" => (D × D × D)
local notation "W" => (F × F × F)
local notation "U" => ((D × D) × (F × F))

/-- Group both planes in the first factor and both distinguished lines in the second. -/
def pairedPlaneCoordinates (e : V ≃ₗ[R] V) (l : W ≃ₗ[S] W) : (V × W) ≃ₜ+ (U × (D × F)) where
  toFun z := (((e.symm z.1).2,(l.symm z.2).2), (e.symm z.1).1,(l.symm z.2).1)
  invFun p := (e (p.2.1,p.1.1), l (p.2.2,p.1.2))
  left_inv := by intro z; exact Prod.ext (e.apply_symm_apply _) (l.apply_symm_apply _)
  right_inv := by intro p; simp
  map_add' := by intros; simp
  continuous_toFun := by
    have he : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
    have hl : Continuous l.symm := IsModuleTopology.continuous_of_linearMap l.symm.toLinearMap
    fun_prop
  continuous_invFun := by
    have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    have hl : Continuous l := IsModuleTopology.continuous_of_linearMap l.toLinearMap
    fun_prop

variable
    [MeasurableSpace D] [MeasurableSpace F] [BorelSpace D] [BorelSpace F]
    [SecondCountableTopology D] [SecondCountableTopology F] [T2Space D] [T2Space F]
    [LocallyCompactSpace D] [LocallyCompactSpace F]

theorem IsFrameRestriction.paired_measurePreserving
    {e G : V ≃ₗ[R] V} {l H : W ≃ₗ[S] W}
    {g : (D × D) ≃ₗ[R] (D × D)} {k : (F × F) ≃ₗ[S] (F × F)}
    (hr : IsFrameRestriction e G g) (hf : IsFrameRestriction l H k)
    (du : Measure U) (dz : Measure (V × W)) [du.IsAddHaarMeasure] [dz.IsAddHaarMeasure]
    (h : MeasurePreserving (Prod.map G H) dz dz) : MeasurePreserving (Prod.map g k) du du := by
  have hg : Continuous g := IsModuleTopology.continuous_of_linearMap g.toLinearMap
  have hk : Continuous k := IsModuleTopology.continuous_of_linearMap k.toLinearMap
  apply measurePreserving_first_of_split du dz (pairedPlaneCoordinates e l) h
    (hg.prodMap hk).measurable
  rintro ⟨x,y⟩
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := l.surjective y
  simp [pairedPlaneCoordinates,hr.apply,hf.apply]

end Coordinates
end Langlands.Global.WeilSiegel
