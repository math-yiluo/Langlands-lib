import Langlands.Global.GeometricAdelePatching
import Langlands.Global.AdelicSpreadSeparatedExistenceProof
import Langlands.Global.AdelicSpreadSmoothOpenProof
import Langlands.Global.AdelicFixedModelLocalProductTopology
import Langlands.Global.AdelicFixedModelFiniteTypeProof

/-! # Lifting adelic points after geometric scalar extension -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter Topology NumberField
open scoped TensorProduct NumberField.AdeleRing

namespace Langlands.Global.GeometricLocalTensor

open Langlands.AlgebraicGeometry.PointTopology
open scoped Langlands.Global.FixedModelLocalProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem pi_approx {ι : Type u} {B : ι → Type u} [∀ i, TopologicalSpace (B i)]
    {A : Type u} [TopologicalSpace A] (f : A → ∀ i, B i) (ho : IsOpenMap f)
    (U : Set A) (hu : IsOpen U) (hne : U.Nonempty) (p : A) :
    ∃ q ∈ U, ∀ᶠ i in cofinite, f q i = f p i := by
  classical
  obtain ⟨a, ha⟩ := hne
  let g (s : Finset ι) (i : ι) := if i ∈ s then f a i else f p i
  have hg : Tendsto g atTop (𝓝 (f a)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_finset_mem_atTop i] with s hs
    simp [g, hs]
  obtain ⟨s, q, hq, eq⟩ := (hg.eventually ((ho U hu).eventually_mem (Set.mem_image_of_mem f ha))).exists
  refine ⟨q, hq, ?_⟩
  filter_upwards [s.eventually_cofinite_notMem] with i hi
  simp [eq, g, hi]

section Model

variable (F : Type u) [Field F] [NumberField F] (S : Finset (FinitePlace F))
  (M : Over (Spec (CommRingCat.of ((S : Set (FinitePlace F)).integer F))))
  [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [_root_.AlgebraicGeometry.IsSeparated M.hom]
  (Y : Over (Spec (CommRingCat.of F))) (e : numberFieldModelGenericFiber F S M ≅ Y)

/-- Map a point of an integral level to an adelic point of the generic fiber. -/
def fromLevel (T : AdelicLevelIndexAbove S)
    (p : RingPoint ((S : Set (FinitePlace F)).integer F) M (numberFieldAdeleLevelOver F S T)) :
    NumberFieldAdelePoints F Y :=
  numberFieldSpreadAdelePointEquiv F S M Y e (p.changeRing (numberFieldAdeleLevelOverι F S T).hom)

omit [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [_root_.AlgebraicGeometry.IsSeparated M.hom] in
theorem fromLevel_continuous (T : AdelicLevelIndexAbove S) :
    @Continuous _ _ (numberFieldFixedModelStageTopology F S M T)
      (numberFieldSpreadAdelePointTopology F S M Y e) (fromLevel F S M Y e T) := by
  let := numberFieldFixedModelStageTopology F S M T
  let := numberFieldFixedModelAdelePointTopology F S M
  let := numberFieldSpreadAdelePointTopology F S M Y e
  exact (numberFieldSpreadAdelePointHomeomorph F S M Y e).continuous.comp
    (ringPointCoconeTopology_continuous_ι _ (numberFieldAdeleLevelOverDiagram F S) M
      (numberFieldFixedModelStageTopology F S M) (numberFieldAdeleOverCocone F S) T)

omit [_root_.AlgebraicGeometry.IsSeparated M.hom] in
theorem common_level (p q : NumberFieldAdelePoints F Y) :
    ∃ T : AdelicLevelIndexAbove S, p ∈ Set.range (fromLevel F S M Y e T) ∧
      q ∈ Set.range (fromLevel F S M Y e T) := by
  classical
  have hm : Monotone fun T => Set.range (fromLevel F S M Y e T) := by
    intro T U hTU _ h
    obtain ⟨z, rfl⟩ := h
    refine ⟨z.changeRing (numberFieldAdeleLevelOverMap F S hTU).hom, ?_⟩
    apply congrArg (numberFieldSpreadAdelePointEquiv F S M Y e)
    exact ConcreteCategory.congr_hom ((ringPointCocone _ (numberFieldAdeleLevelOverDiagram F S) M
      (numberFieldAdeleOverCocone F S)).w (homOfLE hTU)) z
  have hh (a : NumberFieldAdelePoints F Y) : ∃ T, a ∈ Set.range (fromLevel F S M Y e T) := by
    obtain ⟨T, z, hz⟩ := (adelicFixedModelFiniteType.2 F S M).1
      ((numberFieldSpreadAdelePointEquiv F S M Y e).symm a)
    exact ⟨T, z, by unfold fromLevel; rw [hz, Equiv.apply_symm_apply]⟩
  obtain ⟨T, ht⟩ := hh p
  obtain ⟨U, hu⟩ := hh q
  let V : AdelicLevelIndexAbove S := ⟨T.val ∪ U.val, T.property.trans Finset.subset_union_left⟩
  exact ⟨V, hm (show T ≤ V from Finset.subset_union_left) ht,
    hm (show U ≤ V from Finset.subset_union_right) hu⟩

omit [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [_root_.AlgebraicGeometry.IsSeparated M.hom] in
theorem fromLevel_eq_at (T : AdelicLevelIndexAbove S)
    (p q : RingPoint ((S : Set (FinitePlace F)).integer F) M (numberFieldAdeleLevelOver F S T))
    (v : {v : FinitePlace F // v ∉ T.val})
    (h : Spec.map (CommRingCat.ofHom (numberFieldLevelFactorProjection F T.val (.inr (.inr v)))) ≫
        p.left = Spec.map (CommRingCat.ofHom
          (numberFieldLevelFactorProjection F T.val (.inr (.inr v)))) ≫ q.left) :
    ringTestMap F (adeleProjection F (.inr v.1)) ≫ fromLevel F S M Y e T p =
      ringTestMap F (adeleProjection F (.inr v.1)) ≫ fromLevel F S M Y e T q := by
  let a := ringTestMap F (adeleProjection F (.inr v.1))
  let i := (numberFieldAdeleLevelOverι F S T).hom
  let b := numberFieldGenericFiberAdelePointEquiv F S M
  suffices he : a ≫ b (p.changeRing i) = a ≫ b (q.changeRing i) by
    change a ≫ (𝟙 _ ≫ b (p.changeRing i) ≫ e.hom) = a ≫ (𝟙 _ ≫ b (q.changeRing i) ≫ e.hom)
    rw [Category.id_comp, Category.id_comp, ← Category.assoc, he, Category.assoc]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc]
    unfold b
    rw [numberFieldGenericFiberAdelePointEquiv_left_fst, numberFieldGenericFiberAdelePointEquiv_left_fst]
    let j : v.1.adicCompletionIntegers F →+* FiniteCompletion F v.1 :=
      (v.1.adicCompletionIntegers F).subtype
    have he := congrArg (Spec.map (CommRingCat.ofHom j) ≫ ·) h
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp] at he
    change Spec.map _ ≫ Spec.map _ ≫ p.left = Spec.map _ ≫ Spec.map _ ≫ q.left
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp]
    exact he
  · exact (Over.w _).trans (Over.w _).symm

/-- Every nonempty open set of adelic points contains a point agreeing with
a prescribed point at all but finitely many places. -/
theorem exists_eventually_eq_of_open
    (U : Set (NumberFieldAdelePoints F Y))
    (hu : @IsOpen _ (numberFieldSpreadAdelePointTopology F S M Y e) U)
    (hne : U.Nonempty) (d : NumberFieldAdelePoints F Y) :
    ∃ z ∈ U, ∀ᶠ v : Place F in cofinite,
      ringTestMap F (adeleProjection F v) ≫ z = ringTestMap F (adeleProjection F v) ≫ d := by
  classical
  obtain ⟨a, ha⟩ := hne
  obtain ⟨T, ⟨p, rfl⟩, ⟨q, rfl⟩⟩ := common_level F S M Y e a d
  let A := ((S : Set (FinitePlace F)).integer F)
  let R := NumberFieldLevelFactor F T.val
  have : CompactSpace M.left := QuasiCompact.compactSpace_of_compactSpace M.hom
  have : QuasiSeparatedSpace M.left := quasiSeparatedSpace_of_quasiSeparated M.hom
  let := numberFieldFixedModelStageTopology F S M T
  let := numberFieldSpreadAdelePointTopology F S M Y e
  let := localProductPointTopology A R M
  let : ∀ i, TopologicalSpace (RingPoint A M (R i)) := fun i => schemePointTopology A M (R i)
  let b := FixedModelLocalProduct.numberFieldStageHomeomorph F S T M
  have hb : IsHomeomorph (productPointMap A R M) :=
    isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨⟨productPointMap_isInducing_localProductPointTopology A R M, productPointMap_injective A R M⟩,
        productPointMap_surjective A R M⟩
  obtain ⟨z, hz, he⟩ := pi_approx _ (hb.isOpenMap.comp b.isOpenMap)
    (fromLevel F S M Y e T ⁻¹' U) (hu.preimage (fromLevel_continuous F S M Y e T)) ⟨p, ha⟩ q
  refine ⟨fromLevel F S M Y e T z, hz, AdelicGroupPoints.eventually_place_of_finite F ?_⟩
  let j : {v : FinitePlace F // v ∉ T.val} → NumberFieldLevelFactorIndex F T.val :=
    fun v => .inr (.inr v)
  have hj : Function.Injective j := fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
  have hfin := eventually_cofinite.mp (hj.tendsto_cofinite.eventually he)
  filter_upwards [T.val.eventually_cofinite_notMem,
    (hfin.image Subtype.val).eventually_cofinite_notMem] with v hv hv'
  let w : {v : FinitePlace F // v ∉ T.val} := ⟨v, hv⟩
  have hw : productPointMap A R M (b z) (j w) = productPointMap A R M (b q) (j w) :=
    Classical.byContradiction fun hf => hv' ⟨w, hf, rfl⟩
  apply fromLevel_eq_at F S M Y e T z q w
  exact (FixedModelLocalProduct.numberFieldStageHomeomorph_coordinate F S T M z (j w)).symm.trans
    ((congrArg (fun x => x.left) hw).trans
      (FixedModelLocalProduct.numberFieldStageHomeomorph_coordinate F S T M q (j w)))

end Model

/-- On a smooth surjection with geometrically connected fibers and affine
source, one adelic source point suffices for lifting every adelic target
point after extension of the adeles by the algebraic closure. -/
theorem lift_adelic {F : Type u} [Field F] [NumberField F]
    {X Y : Over (Spec (CommRingCat.of F))}
    [IsAffine X.left] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [_root_.AlgebraicGeometry.IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [_root_.AlgebraicGeometry.IsSeparated Y.hom]
    (q : X ⟶ Y) [Smooth q.left] [Surjective q.left] [GeometricallyConnected q.left]
    (a : ringTest F 𝔸[F] ⟶ X) (d : ringTest F 𝔸[F] ⟶ Y) :
    ∃ z : ringTest F (AlgebraicClosure F ⊗[F] 𝔸[F]) ⟶ X,
      z ≫ q = ringTestMap F Algebra.TensorProduct.includeRight ≫ d := by
  obtain ⟨S, M, _, _, _, ⟨e⟩⟩ := numberFieldSpreadSeparatedExistence F ∅ X
  obtain ⟨T, N, _, _, _, ⟨f⟩⟩ := numberFieldSpreadSeparatedExistence F ∅ Y
  let := numberFieldSpreadAdelePointTopology F S.val M X e
  let := numberFieldSpreadAdelePointTopology F T.val N Y f
  have ho := (adelicSpreadSmoothOpen.2 F S.val T.val M N X Y e f q).isOpen_range
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := exists_eventually_eq_of_open F T.val N Y f _ ho
    ⟨_, a, rfl⟩ d
  exact lift_of_eventually q d p hp

end Langlands.Global.GeometricLocalTensor
