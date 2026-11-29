import Langlands.Geometry.Analytic.GroundFieldExtensionRetainedCharts
import Langlands.Geometry.Analytic.GroundFieldExtensionSmallProductCone
import Langlands.Geometry.Analytic.FibreProductChartConeLift

/-! # Lift a commuting cone on an aligned chart after scalar extension -/

noncomputable section

universe u u' v

namespace Langlands.Analytic.FibreProduct.GroundFieldExtension

open _root_.CategoryTheory Limits Set PresentedAffinoidAlgebra AffinoidAtlasPresentation
open PresentedAffinoidAlgebra.GroundFieldExtension (map map_comp isPushout_map spectrumProjection)
open AffinoidAtlasPresentation.GroundFieldExtension
  (retainedPresentation retainedMap retainedMap_admissible_iff)

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : AffinoidAtlasPresentation.{u, v, v} K}
  (f : CompatibleStrongHom A C) (g : CompatibleStrongHom B C)
  [Small.{v} (chartSystem f g).Space]
  (hA : A.atlas.HasAllLocalDomains) (hB : B.atlas.HasAllLocalDomains)
  (hC : C.atlas.HasAllLocalDomains)
  (L : Type u') [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
  {T : AffinoidAtlasPresentation.{u', max u' v, max u' v} L}

local notation "P₀" => smallPresentation f g hA hB hC
local notation "Aₗ" => retainedPresentation K L A
local notation "Bₗ" => retainedPresentation K L B
local notation "Pₗ" => retainedPresentation K L (smallPresentation f g hA hB hC)
local notation "E" => PresentedAffinoidAlgebra.GroundFieldExtension.algebra K L
local notation "F" => retainedMap K L f
local notation "G" => retainedMap K L g
local notation "p" => extendedSmallFst f g hA hB hC L
local notation "q" => extendedSmallSnd f g hA hB hC L

private theorem conePullbacks_comp_eq
    {U V W X : AffinoidAtlasPresentation.{u', max u' v, max u' v} L}
    (a : CompatibleStrongHom U V) (b : CompatibleStrongHom U W)
    (f : CompatibleStrongHom V X) (g : CompatibleStrongHom W X) (h : a.comp f = b.comp g)
    (i : U.atlas.Index) (j : V.atlas.Index) (k : W.atlas.Index) (l : X.atlas.Index)
    (ha : a.baseMap '' range (U.atlas.chart i) ⊆ range (V.atlas.chart j))
    (hb : b.baseMap '' range (U.atlas.chart i) ⊆ range (W.atlas.chart k))
    (hf : f.baseMap '' range (V.atlas.chart j) ⊆ range (X.atlas.chart l))
    (hg : g.baseMap '' range (W.atlas.chart k) ⊆ range (X.atlas.chart l)) :
    (a.pullback i j ha).comp (f.pullback j l hf) = (b.pullback i k hb).comp (g.pullback k l hg) := by
  let haf := a.toStrongHom.comp_admissible f.toStrongHom i j l ha hf
  let hbg := b.toStrongHom.comp_admissible g.toStrongHom i k l hb hg
  exact (CompatibleStrongHom.comp_pullback a f i j l ha hf haf).symm.trans
    ((StrongHom.pullback_congr (congrArg CompatibleStrongHom.toStrongHom h) i l haf hbg).trans
      (CompatibleStrongHom.comp_pullback b g i k l hb hg hbg))

private theorem chartPullback_comp_restrict
    {S U V : AffinoidAtlasPresentation.{u', max u' v, max u' v} L}
    (a : CompatibleStrongHom S V) (p₁ : CompatibleStrongHom U V)
    (i : S.atlas.Index) (j : U.atlas.Index) (k : V.atlas.Index)
    (hS : S.atlas.HasAllLocalDomains)
    (φ : BoundedAlgHom L (U.atlas.algebra j) (S.atlas.algebra i))
    (hp : p₁.baseMap '' range (U.atlas.chart j) ⊆ range (V.atlas.chart k))
    (ha : a.baseMap '' range (S.atlas.chart i) ⊆ range (V.atlas.chart k))
    (hφ : φ.comp (p₁.pullback j k hp) = a.pullback i k ha) :
    (CompatibleStrongHom.fromChartPullback (TopChartPresentation.ofChart S i)
      (IndexedAffinoidAtlas.subspaceAtlas_hasAllLocalDomains hS _
        (S.atlas.isOriginalChartDomain_chart i)) j φ).comp p₁ =
      a.restrictSubspace (range (S.atlas.chart i)) (S.atlas.isOriginalChartDomain_chart i) := by
  let D := TopChartPresentation.ofChart S i
  let hD := IndexedAffinoidAtlas.subspaceAtlas_hasAllLocalDomains hS _
    (S.atlas.isOriginalChartDomain_chart i)
  let aD := a.restrictSubspace (range (S.atlas.chart i)) (S.atlas.isOriginalChartDomain_chart i)
  have haD : aD.baseMap '' range (D.presentation.atlas.chart D.topChart) ⊆
      range (V.atlas.chart k) := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ha ⟨_, ⟨x, rfl⟩, rfl⟩
  exact (CompatibleStrongHom.fromChartPullback_comp D hD j φ p₁ k hp).trans
    ((congrArg (CompatibleStrongHom.fromChartPullback D hD k) hφ).trans
      (CompatibleStrongHom.fromChartPullback_eq D hD k aD haD))

variable (r : PairIndex f g)

omit [Small.{v} (chartSystem f g).Space] in
private theorem pairPushout :
    IsPushout (Z := (E) (C.atlas.algebra (base f g r))) (X := (E) (A.atlas.algebra r.val.1))
      (Y := (E) (B.atlas.algebra r.val.2)) (P := (E) (algebra f g r))
      (map K L (leftBase f g r)) (map K L (rightBase f g r))
      (map K L (leftMap f g r)) (map K L (rightMap f g r)) :=
  isPushout_map L (AffinoidPushout.isPushout (leftBase f g r) (rightBase f g r))

omit [Small.{v} (chartSystem f g).Space] in
private theorem pairConeCondition
    (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hab : a.comp (F) = b.comp (G)) (i : T.atlas.Index)
    (ha : a.baseMap '' range (T.atlas.chart i) ⊆ range ((Aₗ).atlas.chart (ULift.up r.val.1)))
    (hb : b.baseMap '' range (T.atlas.chart i) ⊆ range ((Bₗ).atlas.chart (ULift.up r.val.2))) :
    (a.pullback i (ULift.up r.val.1) ha).comp (map K L (leftBase f g r)) =
      (b.pullback i (ULift.up r.val.2) hb).comp (map K L (rightBase f g r)) := by
  let k := base f g r
  let hf := (retainedMap_admissible_iff K L f r.val.1 k).mpr (isCommonBase_base f g r).1
  let hg := (retainedMap_admissible_iff K L g r.val.2 k).mpr (isCommonBase_base f g r).2
  exact conePullbacks_comp_eq L a b (F) (G) hab i (ULift.up r.val.1) (ULift.up r.val.2) (ULift.up k) ha hb hf hg

private def pairConeBoundedLift
    (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hab : a.comp (F) = b.comp (G)) (i : T.atlas.Index)
    (ha : a.baseMap '' range (T.atlas.chart i) ⊆ range ((Aₗ).atlas.chart (ULift.up r.val.1)))
    (hb : b.baseMap '' range (T.atlas.chart i) ⊆ range ((Bₗ).atlas.chart (ULift.up r.val.2))) :
    BoundedAlgHom L ((E) (algebra f g r)) (T.atlas.algebra i) :=
  (pairPushout f g L r).desc (W := T.atlas.algebra i)
    (a.pullback i (ULift.up r.val.1) ha) (b.pullback i (ULift.up r.val.2) hb)
    (pairConeCondition f g L r a b hab i ha hb)

private def pairRangeIndex (hr : r ∈ goodPairs f g)
    (hne : Nonempty (BanachSpectrum ((E) (algebra f g r)))) : (Pₗ).atlas.Index :=
  let t := spectrumProjection K L (algebra f g r) (Classical.choice hne)
  ULift.up (equivShrink (LocalAtlasIndex f g) ⟨range ((chartSystem f g).chart r),
    ⟨⟨_, mem_range_self t⟩, r, hr, rfl⟩⟩)

private theorem pairRangeIndex_range (hr : r ∈ goodPairs f g)
    (hne : Nonempty (BanachSpectrum ((E) (algebra f g r)))) :
    range ((chartSystem f g).chart (smallRep f g hA hB hC (pairRangeIndex f g hA hB hC L r hr hne).down)) =
      range ((chartSystem f g).chart r) := by
  let t := spectrumProjection K L (algebra f g r) (Classical.choice hne)
  let j : LocalAtlasIndex f g := ⟨range ((chartSystem f g).chart r),
    ⟨⟨_, mem_range_self t⟩, r, hr, rfl⟩⟩
  change range ((chartSystem f g).chart (((equivShrink (LocalAtlasIndex f g)).symm
    (equivShrink (LocalAtlasIndex f g) j)).rep)) = _
  rw [Equiv.symm_apply_apply]
  exact j.range_rep

private theorem fst_chart_subset_of_rangeEq (J : (Pₗ).atlas.Index)
    (h : range ((chartSystem f g).chart (smallRep f g hA hB hC J.down)) = range ((chartSystem f g).chart r)) :
    (smallFstHom f g hA hB hC).baseMap '' range ((P₀).atlas.chart J.down) ⊆ range (A.atlas.chart r.val.1) := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact (smallFstBase_chart f g hA hB hC J.down x).symm ▸
    leftPoint_mem_of_range_subset h.subset x

private theorem snd_chart_subset_of_rangeEq (J : (Pₗ).atlas.Index)
    (h : range ((chartSystem f g).chart (smallRep f g hA hB hC J.down)) = range ((chartSystem f g).chart r)) :
    (smallSndHom f g hA hB hC).baseMap '' range ((P₀).atlas.chart J.down) ⊆ range (B.atlas.chart r.val.2) := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact (smallSndBase_chart f g hA hB hC J.down x).symm ▸
    rightPoint_mem_of_range_subset h.subset x

private theorem rangeRestriction_comp_fst (J : (Pₗ).atlas.Index)
    (h : range ((chartSystem f g).chart (smallRep f g hA hB hC J.down)) = range ((chartSystem f g).chart r)) :
    (rangeRestriction f g h.symm.subset).comp
      (smallFstPullback f g hA hB hC J.down r.val.1 (fst_chart_subset_of_rangeEq f g hA hB hC L r J h)) =
      leftMap f g r := by
  have hmem := leftPoint_mem_of_range_subset h.subset
  exact (A.atlas.eq_changeMapChart r.val.1 r.val.1 (algebra f g r) (leftMap f g r)
    (fun x => ⟨_, rfl⟩) _ (isMapChartChange_rangeRestriction_left f g h.symm.subset r.val.1 hmem)).trans
      (A.atlas.changeMapChart_self _ _ _ _)

private theorem rangeRestriction_comp_snd (J : (Pₗ).atlas.Index)
    (h : range ((chartSystem f g).chart (smallRep f g hA hB hC J.down)) = range ((chartSystem f g).chart r)) :
    (rangeRestriction f g h.symm.subset).comp
      (smallSndPullback f g hA hB hC J.down r.val.2 (snd_chart_subset_of_rangeEq f g hA hB hC L r J h)) =
      rightMap f g r := by
  have hmem := rightPoint_mem_of_range_subset h.subset
  exact (B.atlas.eq_changeMapChart r.val.2 r.val.2 (algebra f g r) (rightMap f g r)
    (fun x => ⟨_, rfl⟩) _ (isMapChartChange_rangeRestriction_right f g h.symm.subset r.val.2 hmem)).trans
      (B.atlas.changeMapChart_self _ _ _ _)

private theorem extendedFst_admissible (J : (Pₗ).atlas.Index)
    (h : range ((chartSystem f g).chart (smallRep f g hA hB hC J.down)) = range ((chartSystem f g).chart r)) :
    (p).baseMap '' range ((Pₗ).atlas.chart J) ⊆ range ((Aₗ).atlas.chart (ULift.up r.val.1)) :=
  (retainedMap_admissible_iff K L (smallFstHom f g hA hB hC) J.down r.val.1).mpr
    (fst_chart_subset_of_rangeEq f g hA hB hC L r J h)

private theorem extendedSnd_admissible (J : (Pₗ).atlas.Index)
    (h : range ((chartSystem f g).chart (smallRep f g hA hB hC J.down)) = range ((chartSystem f g).chart r)) :
    (q).baseMap '' range ((Pₗ).atlas.chart J) ⊆ range ((Bₗ).atlas.chart (ULift.up r.val.2)) :=
  (retainedMap_admissible_iff K L (smallSndHom f g hA hB hC) J.down r.val.2).mpr
    (snd_chart_subset_of_rangeEq f g hA hB hC L r J h)

private theorem extendedFst_rangeRestriction_comp (J : (Pₗ).atlas.Index)
    (h : range ((chartSystem f g).chart (smallRep f g hA hB hC J.down)) = range ((chartSystem f g).chart r)) :
    (map K L (rangeRestriction f g h.symm.subset)).comp
      ((p).pullback J (ULift.up r.val.1) (extendedFst_admissible f g hA hB hC L r J h)) =
      map K L (leftMap f g r) := by
  let R := rangeRestriction f g h.symm.subset
  let p₀ := smallFstPullback f g hA hB hC J.down r.val.1
    (fst_chart_subset_of_rangeEq f g hA hB hC L r J h)
  change (map K L R).comp (map K L p₀) = _
  exact (map_comp (K := K) (L := L) R p₀).symm.trans
    (congrArg (map K L) (rangeRestriction_comp_fst f g hA hB hC L r J h))

private theorem extendedSnd_rangeRestriction_comp (J : (Pₗ).atlas.Index)
    (h : range ((chartSystem f g).chart (smallRep f g hA hB hC J.down)) = range ((chartSystem f g).chart r)) :
    (map K L (rangeRestriction f g h.symm.subset)).comp
      ((q).pullback J (ULift.up r.val.2) (extendedSnd_admissible f g hA hB hC L r J h)) =
      map K L (rightMap f g r) := by
  let R := rangeRestriction f g h.symm.subset
  let q₀ := smallSndPullback f g hA hB hC J.down r.val.2
    (snd_chart_subset_of_rangeEq f g hA hB hC L r J h)
  change (map K L R).comp (map K L q₀) = _
  exact (map_comp (K := K) (L := L) R q₀).symm.trans
    (congrArg (map K L) (rangeRestriction_comp_snd f g hA hB hC L r J h))

/-- The actual local compatible lift of a cone chart to a chosen extended
representative of the original good pair range. -/
def extendedConeChartLift
    (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hab : a.comp (F) = b.comp (G)) (hT : T.atlas.HasAllLocalDomains)
    (i : T.atlas.Index) (hr : r ∈ goodPairs f g)
    (ha : a.baseMap '' range (T.atlas.chart i) ⊆ range ((Aₗ).atlas.chart (ULift.up r.val.1)))
    (hb : b.baseMap '' range (T.atlas.chart i) ⊆ range ((Bₗ).atlas.chart (ULift.up r.val.2)))
    (hne : Nonempty (BanachSpectrum (T.atlas.algebra i))) :
    CompatibleStrongHom (T.chartPresentation i) (Pₗ) := by
  let μ := pairConeBoundedLift f g L r a b hab i ha hb
  let he : Nonempty (BanachSpectrum ((E) (algebra f g r))) :=
    ⟨BanachSpectrum.comap μ.toBoundedRingHom (Classical.choice hne)⟩
  let J := pairRangeIndex f g hA hB hC L r hr he
  let hJ := pairRangeIndex_range f g hA hB hC L r hr he
  exact CompatibleStrongHom.fromChartPullback (TopChartPresentation.ofChart T i)
    (IndexedAffinoidAtlas.subspaceAtlas_hasAllLocalDomains hT _ (T.atlas.isOriginalChartDomain_chart i))
    J (μ.comp (map K L (rangeRestriction f g hJ.symm.subset)))

/-- The first projection of the local lift is the first cone leg on the
entire source domain, with its complete bounded pullbacks. -/
theorem extendedConeChartLift_comp_fst
    (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hab : a.comp (F) = b.comp (G)) (hT : T.atlas.HasAllLocalDomains)
    (i : T.atlas.Index) (hr : r ∈ goodPairs f g)
    (ha : a.baseMap '' range (T.atlas.chart i) ⊆ range ((Aₗ).atlas.chart (ULift.up r.val.1)))
    (hb : b.baseMap '' range (T.atlas.chart i) ⊆ range ((Bₗ).atlas.chart (ULift.up r.val.2)))
    (hne : Nonempty (BanachSpectrum (T.atlas.algebra i))) :
    (extendedConeChartLift f g hA hB hC L r a b hab hT i hr ha hb hne).comp (p) =
      a.restrictSubspace (range (T.atlas.chart i)) (T.atlas.isOriginalChartDomain_chart i) := by
  let μ := pairConeBoundedLift f g L r a b hab i ha hb
  let he : Nonempty (BanachSpectrum ((E) (algebra f g r))) :=
    ⟨BanachSpectrum.comap μ.toBoundedRingHom (Classical.choice hne)⟩
  let J := pairRangeIndex f g hA hB hC L r hr he
  let hJ := pairRangeIndex_range f g hA hB hC L r hr he
  let hF := extendedFst_admissible f g hA hB hC L r J hJ
  let R := rangeRestriction f g hJ.symm.subset
  have hR : (map K L R).comp ((p).pullback J (ULift.up r.val.1) hF) = map K L (leftMap f g r) :=
    extendedFst_rangeRestriction_comp f g hA hB hC L r J hJ
  have hμ : μ.comp (map K L (leftMap f g r)) = a.pullback i (ULift.up r.val.1) ha :=
    (pairPushout f g L r).inl_desc (W := T.atlas.algebra i)
      (a.pullback i (ULift.up r.val.1) ha) (b.pullback i (ULift.up r.val.2) hb) (pairConeCondition f g L r a b hab i ha hb)
  have hbound : (μ.comp (map K L R)).comp ((p).pullback J (ULift.up r.val.1) hF) = a.pullback i (ULift.up r.val.1) ha :=
    (BoundedAlgHom.comp_assoc μ _ _).trans ((congrArg μ.comp hR).trans hμ)
  exact chartPullback_comp_restrict L a (p) i J (ULift.up r.val.1) hT (μ.comp (map K L R)) hF ha hbound

/-- The second projection of the local lift is the second cone leg on the
entire source domain, with its complete bounded pullbacks. -/
theorem extendedConeChartLift_comp_snd
    (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hab : a.comp (F) = b.comp (G)) (hT : T.atlas.HasAllLocalDomains)
    (i : T.atlas.Index) (hr : r ∈ goodPairs f g)
    (ha : a.baseMap '' range (T.atlas.chart i) ⊆ range ((Aₗ).atlas.chart (ULift.up r.val.1)))
    (hb : b.baseMap '' range (T.atlas.chart i) ⊆ range ((Bₗ).atlas.chart (ULift.up r.val.2)))
    (hne : Nonempty (BanachSpectrum (T.atlas.algebra i))) :
    (extendedConeChartLift f g hA hB hC L r a b hab hT i hr ha hb hne).comp (q) =
      b.restrictSubspace (range (T.atlas.chart i)) (T.atlas.isOriginalChartDomain_chart i) := by
  let μ := pairConeBoundedLift f g L r a b hab i ha hb
  let he : Nonempty (BanachSpectrum ((E) (algebra f g r))) :=
    ⟨BanachSpectrum.comap μ.toBoundedRingHom (Classical.choice hne)⟩
  let J := pairRangeIndex f g hA hB hC L r hr he
  let hJ := pairRangeIndex_range f g hA hB hC L r hr he
  let hG := extendedSnd_admissible f g hA hB hC L r J hJ
  let R := rangeRestriction f g hJ.symm.subset
  have hR : (map K L R).comp ((q).pullback J (ULift.up r.val.2) hG) = map K L (rightMap f g r) :=
    extendedSnd_rangeRestriction_comp f g hA hB hC L r J hJ
  have hμ : μ.comp (map K L (rightMap f g r)) = b.pullback i (ULift.up r.val.2) hb :=
    (pairPushout f g L r).inr_desc (W := T.atlas.algebra i)
      (a.pullback i (ULift.up r.val.1) ha) (b.pullback i (ULift.up r.val.2) hb) (pairConeCondition f g L r a b hab i ha hb)
  have hbound : (μ.comp (map K L R)).comp ((q).pullback J (ULift.up r.val.2) hG) = b.pullback i (ULift.up r.val.2) hb :=
    (BoundedAlgHom.comp_assoc μ _ _).trans ((congrArg μ.comp hR).trans hμ)
  exact chartPullback_comp_restrict L b (q) i J (ULift.up r.val.2) hT (μ.comp (map K L R)) hG hb hbound

end Langlands.Analytic.FibreProduct.GroundFieldExtension
