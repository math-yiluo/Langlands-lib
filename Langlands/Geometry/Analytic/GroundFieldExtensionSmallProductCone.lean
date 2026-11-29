import Langlands.Geometry.Analytic.GroundFieldExtensionRetainedCharts
import Langlands.Geometry.Analytic.GroundFieldExtensionTopChartPullbacks
import Langlands.Geometry.Analytic.FibreProductSmallCone

/-! # The extended small fibre-product cone and uniqueness -/

noncomputable section

universe u u' v

namespace Langlands.Analytic.FibreProduct.GroundFieldExtension

open _root_.CategoryTheory Limits Set PresentedAffinoidAlgebra AffinoidAtlasPresentation
open PresentedAffinoidAlgebra.GroundFieldExtension (map isPushout_map)
open AffinoidAtlasPresentation.GroundFieldExtension
  (retainedPresentation retainedMap retainedMap_admissible_iff projection_pointMap)

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : AffinoidAtlasPresentation.{u, v, v} K}
  (f : CompatibleStrongHom A C) (g : CompatibleStrongHom B C)
  [Small.{v} (chartSystem f g).Space]
  (hA : A.atlas.HasAllLocalDomains) (hB : B.atlas.HasAllLocalDomains)
  (hC : C.atlas.HasAllLocalDomains)
  (L : Type u') [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]

local notation "P" => smallPresentation f g hA hB hC
local notation "Aₗ" => retainedPresentation K L A
local notation "Bₗ" => retainedPresentation K L B
local notation "Pₗ" => retainedPresentation K L (smallPresentation f g hA hB hC)

/-- The scalar extension of the first complete strong projection of the
small fibre-product presentation. -/
def extendedSmallFst : CompatibleStrongHom (Pₗ) (Aₗ) :=
  retainedMap K L (smallFstHom f g hA hB hC)

/-- The scalar extension of the second complete strong projection of the
small fibre-product presentation. -/
def extendedSmallSnd : CompatibleStrongHom (Pₗ) (Bₗ) :=
  retainedMap K L (smallSndHom f g hA hB hC)

local notation "p" => extendedSmallFst f g hA hB hC L
local notation "q" => extendedSmallSnd f g hA hB hC L

/-- Membership in the range of a retained pair chart is still detected by
the two extended projections to its factor chart ranges. -/
theorem mem_range_extendedSmall_chart_iff (J : (Pₗ).atlas.Index) (z : (Pₗ).space) :
    z ∈ range ((Pₗ).atlas.chart J) ↔
      (p).baseMap z ∈ range ((Aₗ).atlas.chart (ULift.up (smallRep f g hA hB hC J.down).val.1)) ∧
        (q).baseMap z ∈ range ((Bₗ).atlas.chart (ULift.up (smallRep f g hA hB hC J.down).val.2)) := by
  let r := smallRep f g hA hB hC J.down
  let π₀ := IndexedAffinoidAtlas.GroundFieldExtension.projection K L (P).atlas
  let π₁ := IndexedAffinoidAtlas.GroundFieldExtension.projection K L A.atlas
  let π₂ := IndexedAffinoidAtlas.GroundFieldExtension.projection K L B.atlas
  have hl : π₁ ((p).baseMap z) = smallFstBase f g hA hB hC (π₀ z) :=
    projection_pointMap K L (smallFstHom f g hA hB hC).toStrongHom (smallFstHom f g hA hB hC).compatible z
  have hr : π₂ ((q).baseMap z) = smallSndBase f g hA hB hC (π₀ z) :=
    projection_pointMap K L (smallSndHom f g hA hB hC).toStrongHom (smallSndHom f g hA hB hC).compatible z
  refine (Iff.of_eq (congrArg (fun U => z ∈ U)
    (IndexedAffinoidAtlas.GroundFieldExtension.range_chart K L (P).atlas J.down))).trans ?_
  refine (mem_range_small_chart_iff f g hA hB hC J.down (π₀ z)).trans (and_congr ?_ ?_)
  · exact (Iff.of_eq (congrArg (fun x => x ∈ range (A.atlas.chart r.val.1)) hl.symm)).trans
      (Iff.of_eq (congrArg (fun U => (p).baseMap z ∈ U)
        (IndexedAffinoidAtlas.GroundFieldExtension.range_chart K L A.atlas r.val.1))).symm
  · exact (Iff.of_eq (congrArg (fun x => x ∈ range (B.atlas.chart r.val.2)) hr.symm)).trans
      (Iff.of_eq (congrArg (fun U => (q).baseMap z ∈ U)
        (IndexedAffinoidAtlas.GroundFieldExtension.range_chart K L B.atlas r.val.2))).symm

/-- The bounded first projection on a retained pair is the scalar extension
of its original bounded left leg. -/
theorem extendedSmallFst_chartPullback (J : (Pₗ).atlas.Index)
    (h : (p).baseMap '' range ((Pₗ).atlas.chart J) ⊆ range ((Aₗ).atlas.chart (ULift.up (smallRep f g hA hB hC J.down).val.1))) :
    (p).pullback J _ h = map K L (leftMap f g (smallRep f g hA hB hC J.down)) := by
  let r := smallRep f g hA hB hC J.down
  let p₀ := smallFstHom f g hA hB hC
  let h₀ := (retainedMap_admissible_iff K L p₀ J.down r.val.1).mp h
  change map K L (smallFstPullback f g hA hB hC J.down r.val.1 h₀) = _
  unfold smallFstPullback
  exact congrArg (map K L) (A.atlas.changeMapChart_self r.val.1 _ (leftMap f g r) _)

/-- The bounded second projection on a retained pair is the scalar extension
of its original bounded right leg. -/
theorem extendedSmallSnd_chartPullback (J : (Pₗ).atlas.Index)
    (h : (q).baseMap '' range ((Pₗ).atlas.chart J) ⊆ range ((Bₗ).atlas.chart (ULift.up (smallRep f g hA hB hC J.down).val.2))) :
    (q).pullback J _ h = map K L (rightMap f g (smallRep f g hA hB hC J.down)) := by
  let r := smallRep f g hA hB hC J.down
  let q₀ := smallSndHom f g hA hB hC
  let h₀ := (retainedMap_admissible_iff K L q₀ J.down r.val.2).mp h
  change map K L (smallSndPullback f g hA hB hC J.down r.val.2 h₀) = _
  unfold smallSndPullback
  exact congrArg (map K L) (B.atlas.changeMapChart_self r.val.2 _ (rightMap f g r) _)

private theorem pullback_comp_of_eq
    {U V W : AffinoidAtlasPresentation.{u', max u' v, max u' v} L}
    (a b : CompatibleStrongHom U V) (c : CompatibleStrongHom V W) (h : a.comp c = b.comp c)
    (i : U.atlas.Index) (j : V.atlas.Index) (k : W.atlas.Index)
    (ha : a.baseMap '' range (U.atlas.chart i) ⊆ range (V.atlas.chart j))
    (hb : b.baseMap '' range (U.atlas.chart i) ⊆ range (V.atlas.chart j))
    (hc : c.baseMap '' range (V.atlas.chart j) ⊆ range (W.atlas.chart k)) :
    (a.pullback i j ha).comp (c.pullback j k hc) = (b.pullback i j hb).comp (c.pullback j k hc) := by
  let hac := a.toStrongHom.comp_admissible c.toStrongHom i j k ha hc
  let hbc := b.toStrongHom.comp_admissible c.toStrongHom i j k hb hc
  exact (CompatibleStrongHom.comp_pullback a c i j k ha hc hac).symm.trans
    ((StrongHom.pullback_congr (congrArg CompatibleStrongHom.toStrongHom h) i k hac hbc).trans
      (CompatibleStrongHom.comp_pullback b c i j k hb hc hbc))

/-- The extended projections jointly determine complete compatible strong
maps into the extended small fibre-product presentation. -/
theorem extendedSmall_hom_ext {T : AffinoidAtlasPresentation.{u', max u' v, max u' v} L}
    (a b : CompatibleStrongHom T (Pₗ))
    (hfst : a.comp (p) = b.comp (p)) (hsnd : a.comp (q) = b.comp (q)) : a = b := by
  have htest : ∀ i : T.atlas.Index, ∃ (J : (Pₗ).atlas.Index)
      (ha : a.baseMap '' range (T.atlas.chart i) ⊆ range ((Pₗ).atlas.chart J))
      (hb : b.baseMap '' range (T.atlas.chart i) ⊆ range ((Pₗ).atlas.chart J)),
      a.pullback i J ha = b.pullback i J hb := by
    intro i
    obtain ⟨J, ha⟩ := a.target_exists i
    let r := smallRep f g hA hB hC J.down
    have hJ := mem_range_extendedSmall_chart_iff f g hA hB hC L J
    have hb : b.baseMap '' range (T.atlas.chart i) ⊆ range ((Pₗ).atlas.chart J) := by
      rintro _ ⟨x, hx, rfl⟩
      have he₁ : (p).baseMap (a.baseMap x) = (p).baseMap (b.baseMap x) :=
        congrArg (fun m : CompatibleStrongHom T (Aₗ) => m.baseMap x) hfst
      have he₂ : (q).baseMap (a.baseMap x) = (q).baseMap (b.baseMap x) :=
        congrArg (fun m : CompatibleStrongHom T (Bₗ) => m.baseMap x) hsnd
      exact (hJ _).mpr ⟨he₁ ▸ ((hJ _).mp (ha ⟨x, hx, rfl⟩)).1,
        he₂ ▸ ((hJ _).mp (ha ⟨x, hx, rfl⟩)).2⟩
    refine ⟨J, ha, hb, ?_⟩
    have hp : (p).baseMap '' range ((Pₗ).atlas.chart J) ⊆ range ((Aₗ).atlas.chart (ULift.up r.val.1)) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ((hJ x).mp hx).1
    have hq : (q).baseMap '' range ((Pₗ).atlas.chart J) ⊆ range ((Bₗ).atlas.chart (ULift.up r.val.2)) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ((hJ x).mp hx).2
    have hl := pullback_comp_of_eq L a b (p) hfst i J (ULift.up r.val.1) ha hb hp
    have hr := pullback_comp_of_eq L a b (q) hsnd i J (ULift.up r.val.2) ha hb hq
    have hs := isPushout_map L (AffinoidPushout.isPushout (leftBase f g r) (rightBase f g r))
    apply hs.hom_ext
    · exact ((congrArg (a.pullback i J ha).comp (extendedSmallFst_chartPullback f g hA hB hC L J hp)).symm.trans hl).trans
        (congrArg (b.pullback i J hb).comp (extendedSmallFst_chartPullback f g hA hB hC L J hp))
    · exact ((congrArg (a.pullback i J ha).comp (extendedSmallSnd_chartPullback f g hA hB hC L J hq)).symm.trans hr).trans
        (congrArg (b.pullback i J hb).comp (extendedSmallSnd_chartPullback f g hA hB hC L J hq))
  have hbase : a.baseMap = b.baseMap := by
    apply ContinuousMap.ext
    intro x
    obtain ⟨i, s, rfl⟩ := mem_iUnion.mp (T.atlas.isNet_chartFamily.1.covers.symm ▸ mem_univ x)
    obtain ⟨J, ha, hb, he⟩ := htest i
    exact (a.chart_comm i J ha s).symm.trans
      ((congrArg (fun m : BoundedAlgHom L ((Pₗ).atlas.algebra J) (T.atlas.algebra i) =>
        (Pₗ).atlas.chart J (BanachSpectrum.comap m.toBoundedRingHom s)) he).trans (b.chart_comm i J hb s))
  refine CompatibleStrongHom.ext_of_pullback hbase fun i => ?_
  obtain ⟨J, ha, hb, he⟩ := htest i
  exact ⟨J, ha, he⟩

end Langlands.Analytic.FibreProduct.GroundFieldExtension
