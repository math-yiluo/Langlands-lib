import Langlands.Geometry.Analytic.GeneralizedAffinoid.GroundFieldExtensionDomainSections
import Langlands.Geometry.Analytic.GroundFieldExtensionSemilinearPoints
import Langlands.Geometry.Analytic.LocalizedPullbackDescent
import Langlands.Geometry.Analytic.SemilinearAffinoidProbeNormalization

/-! # Bounded section estimates on normalized probes after scalar extension -/

noncomputable section

open CategoryTheory Filter Set
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v z

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField
open CompatibleAtlasPresentation
  (localizationFunctor localizedSaturationFunctor localizedSaturationFunctor_map saturationFunctor)
open AffinoidAtlasPresentation.GroundFieldExtension.CompleteField (compatibleExtend compatibleExtendComp)
open IndexedAffinoidAtlas.GroundFieldExtension
open PresentedAffinoidAlgebra (Domain)
open PresentedAffinoidAlgebra.GroundFieldExtension
open SemilinearAffinoidProbe (saturatedChartProbe)

variable {K L : CompleteUltrametricField.{u}} (e : K ⟶ L)
  (A : K.CompatibleCategory.{u, v})
  {G : Type z} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (ρ : G →* CoefficientAutomorphisms e)
  (hρ : ∀ t : L, Continuous (fun g : G => (ρ g).val t))

private abbrev extendedPresentation : L.CompatibleCategory.{u, v} :=
  (compatibleExtend.{u, v} e).obj A

private abbrev fieldLocalization (M : CompleteUltrametricField.{u}) :
    M.CompatibleCategory.{u, v} ⥤ M.CompatibleAnalyticCategory.{u, v} :=
  localizationFunctor

local notation "B" => (extendedPresentation e A)
local notation "S" => (saturationFunctor.obj B)
local notation "QK" => localizationFunctor (K := K.carrier)
local notation "QL" => fieldLocalization L

private abbrev chartRepresentative (i : (S).presentation.atlas.Index) :=
  (B).presentation.atlas.saturatedRepresentative i

/-- The open subgroup for the finite rational cover of a stored
saturated chart and all of the cover's pairwise intersections. -/
def saturatedChartSectionSubgroup (i : (S).presentation.atlas.Index) : OpenSubgroup G :=
  letI := e.normedAlgebra
  let U := chartRepresentative e A i
  domainCoverSectionOpenSubgroup K L (A.presentation.atlas.algebra U.index)
    (Domain.finiteRationalCoverData U.domain) ρ hρ

/-- The descended section map on the full algebra of the normalized probe. -/
def saturatedChartSectionMap (i : (S).presentation.atlas.Index)
    (g : saturatedChartSectionSubgroup e A ρ hρ i) :
    BoundedRingHom (saturatedChartProbe B i).algebra (saturatedChartProbe B i).algebra :=
  letI := e.normedAlgebra
  let U := chartRepresentative e A i
  openDomainSectionMap K L (A.presentation.atlas.algebra U.index)
    (Domain.finiteRationalCoverData U.domain) ρ hρ g

private theorem saturatedChartSectionMap_point (i : (S).presentation.atlas.Index)
    (g : saturatedChartSectionSubgroup e A ρ hρ i)
    (x : BanachSpectrum (saturatedChartProbe B i).algebra) :
    letI := e.normedAlgebra
    let a := A.presentation.atlas
    let U := chartRepresentative e A i
    (chartSystem K L a).chart U.index
        (BanachSpectrum.comap U.domain.baseMap.toBoundedRingHom
          (BanachSpectrum.comap (saturatedChartSectionMap e A ρ hρ i g⁻¹) x)) =
      coefficientPointMap K L a (ρ g) ((chartSystem K L a).chart U.index
        (BanachSpectrum.comap U.domain.baseMap.toBoundedRingHom x)) := by
  let := e.normedAlgebra
  let a := A.presentation.atlas
  let U := chartRepresentative e A i
  have h := comap_openDomainSectionMap K L (a.algebra U.index)
    (Domain.finiteRationalCoverData U.domain) ρ hρ g⁻¹ x
  change _ = BanachSpectrum.comap (coefficientHom K L (a.algebra U.index)
    (ρ (g.val⁻¹))).toBoundedRingHom (BanachSpectrum.comap U.domain.baseMap.toBoundedRingHom x) at h
  rw [map_inv] at h
  exact (congrArg ((chartSystem K L a).chart U.index) h).trans
    (coefficientPointMap_chart K L a (ρ g) U.index
      (BanachSpectrum.comap U.domain.baseMap.toBoundedRingHom x)).symm

/-- The common open subgroup of the rational cover preserves the image
of the normalized affinoid probe under the actual analytic action. -/
theorem saturatedChartProbe_image_coefficientLift (i : (S).presentation.atlas.Index)
    (g : saturatedChartSectionSubgroup e A ρ hρ i) :
    underlyingMap (coefficientLift e ((QK).obj A) (ρ g)) ''
        range (underlyingMap (saturatedChartProbe B i).arrow) =
      range (underlyingMap (saturatedChartProbe B i).arrow) := by
  let := e.normedAlgebra
  let a := A.presentation.atlas
  let U := chartRepresentative e A i
  rw [SemilinearAffinoidProbe.range_underlyingMap_saturatedChartProbe]
  let F (x : BanachSpectrum (saturatedChartProbe B i).algebra) :=
    (chartSystem K L a).chart U.index (BanachSpectrum.comap U.domain.baseMap.toBoundedRingHom x)
  change underlyingMap (coefficientLift e ((QK).obj A) (ρ g)) '' range F = range F
  have hmap (k : saturatedChartSectionSubgroup e A ρ hρ i) :
      MapsTo (coefficientPointMap K L a (ρ k)) (range F) (range F) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨BanachSpectrum.comap (saturatedChartSectionMap e A ρ hρ i k⁻¹) x,
      saturatedChartSectionMap_point e A ρ hρ i k x⟩
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    rw [underlyingMap_coefficientLift_apply]
    exact hmap g hy
  · intro y hy
    use coefficientPointMap K L a (ρ (g⁻¹ : saturatedChartSectionSubgroup e A ρ hρ i)) y,
      hmap g⁻¹ hy
    rw [underlyingMap_coefficientLift_apply]
    have hinv (x : (chartSystem K L a).Space) :
        coefficientPointMap K L a (ρ g) (coefficientPointMap K L a (ρ g.val⁻¹) x) = x := by
      let := coefficientMulAction K L a ρ
      exact smul_inv_smul g.val x
    exact hinv y

private def ChartAdmissible {M : CompleteUltrametricField.{u}}
    {T W : M.CompatibleCategory.{u, v}} (m : T ⟶ W)
    (i : T.presentation.atlas.Index) (j : W.presentation.atlas.Index) : Prop :=
  m.baseMap '' range (T.presentation.atlas.chart i) ⊆ range (W.presentation.atlas.chart j)

section TowerComparison

variable {M : CompleteUltrametricField.{u}} (d : L ⟶ M) (f : K ⟶ M) (h : e ≫ d = f)

private def towerComparison :
    (compatibleExtend f).obj A ⟶ (compatibleExtend d).obj B :=
  eqToHom (congrArg (fun k => (compatibleExtend k).obj A) h.symm) ≫
    (compatibleExtendComp e d).hom.app A

private theorem towerComparison_parent_admissible (j : A.presentation.atlas.Index) :
    ChartAdmissible (towerComparison e A d f h) j j := by
  subst f
  let := e.normedAlgebra
  let := d.normedAlgebra
  let := (e ≫ d).normedAlgebra
  let : IsScalarTower K L M := e.isScalarTower_comp d
  simp only [ChartAdmissible, towerComparison, eqToHom_refl, Category.id_comp]
  exact (towerAdmissible_iff K L M A.presentation.atlas j j).2 Subset.rfl

set_option maxHeartbeats 1200000 in
private theorem towerComparison_pullback_iota (j : A.presentation.atlas.Index) :
    letI := e.normedAlgebra
    letI := d.normedAlgebra
    letI := f.normedAlgebra
    let β := towerComparison e A d f h
    ∀ (hj : ChartAdmissible β j j)
      (s : chartAlgebra K L A.presentation.atlas j),
      β.pullback j j hj
          (iota L M (chartAlgebra K L A.presentation.atlas j) s) =
        towerProjectionPullback e d f h (A.presentation.atlas.algebra j) s := by
  subst f
  let := e.normedAlgebra
  let := d.normedAlgebra
  let := (e ≫ d).normedAlgebra
  let : IsScalarTower K L M := e.isScalarTower_comp d
  dsimp only
  intro hj s
  simp only [towerComparison, eqToHom_refl, Category.id_comp] at hj ⊢
  change (towerCompatibleHom K L M A.presentation.atlas).pullback j j _
    (iota L M (chartAlgebra K L A.presentation.atlas j) s) = _
  rw [towerCompatibleHom_pullback_same K L M A.presentation.atlas j]
  rfl

end TowerComparison

set_option maxHeartbeats 800000 in
private theorem towerComparison_pullback_coefficient (σ : CoefficientAutomorphisms e)
    (j : A.presentation.atlas.Index) :
    letI := e.normedAlgebra
    let d := coefficientFieldMap σ
    letI := d.normedAlgebra
    let β := towerComparison e A d e (comp_coefficientFieldMap σ)
    ∀ (hj : ChartAdmissible β j j)
      (s : chartAlgebra K L A.presentation.atlas j),
      β.pullback j j hj (iota L L (chartAlgebra K L A.presentation.atlas j) s) =
        coefficientHom K L (A.presentation.atlas.algebra j) σ s := by
  let := e.normedAlgebra
  let := (coefficientFieldMap σ).normedAlgebra
  dsimp only
  intro hj s
  let C := chartAlgebra K L A.presentation.atlas j
  calc
    _ = towerProjectionPullback e (coefficientFieldMap σ) e
          (comp_coefficientFieldMap σ) (A.presentation.atlas.algebra j) s :=
      @towerComparison_pullback_iota.{u, v} K L e A L (coefficientFieldMap σ) e
        (comp_coefficientFieldMap σ) j hj s
    _ = _ :=
      congrArg (fun φ : BoundedAlgHom K C C => φ s)
        (towerProjectionPullback_eq_coefficientHom e σ (A.presentation.atlas.algebra j))

private theorem localizationFunctor_map_coefficientTower (σ : CoefficientAutomorphisms e) :
    (QL).map (towerComparison e A (coefficientFieldMap σ⁻¹) e
      (comp_coefficientFieldMap σ⁻¹)) = coefficientLiftMap e ((QK).obj A) σ := by
  unfold towerComparison coefficientLiftMap
  rw [Functor.map_comp, eqToHom_map, localizedExtendComp_hom_app]

section StrongSquare

variable {M : CompleteUltrametricField.{u}} {T W : M.CompatibleCategory.{u, v}}

local notation "Q" => fieldLocalization M
local notation "T₀" => withField M (Functor.obj (fieldLocalization M) T)
local notation "W₀" => withField M (Functor.obj (fieldLocalization M) W)

private theorem strongSquare_of_homMk_square (d : M ⟶ M)
    (m : T ⟶ W) (α : T ⟶ (compatibleExtend d).obj T) (β : W ⟶ (compatibleExtend d).obj W)
    (h : homMk (X := T₀) (Y := T₀) d ((Q).map α) ≫ (fixedFieldAnalyticInclusion M).map ((Q).map m) =
      (fixedFieldAnalyticInclusion M).map ((Q).map m) ≫ homMk (X := W₀) (Y := W₀) d ((Q).map β)) :
    α ≫ (compatibleExtend d).map m = m ≫ β := by
  rw [homMk_comp_fixedField, fixedField_comp_homMk] at h
  have hm := ((Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp h).2
  change (Q).map α ≫ (localizedExtend d).map ((Q).map m) =
    ((Q).map m ≫ (Q).map β) ≫ eqToHom _ at hm
  apply saturationFunctor.map_injective
  apply SaturatedAtlasPresentation.localizationFunctor_map_injective
  change SaturatedAtlasPresentation.localizationFunctor.map (saturationFunctor.map _) =
    SaturatedAtlasPresentation.localizationFunctor.map (saturationFunctor.map _)
  rw [← localizedSaturationFunctor_map, ← localizedSaturationFunctor_map]
  apply congrArg localizedSaturationFunctor.map
  rw [Functor.map_comp, Functor.map_comp, ← localizedExtend_map d m]
  simpa only [eqToHom_refl, Category.comp_id] using hm

end StrongSquare

section PullbackSquare

variable {M : CompleteUltrametricField.{u}} {W : M.CompatibleCategory.{u, v}}
  (V : SemilinearAffinoidProbe (withField M (localizationFunctor.obj W)))
  (d : M ⟶ M)

local notation "Q" => fieldLocalization M
local notation "V₀" => withField M (localizationFunctor.obj V.atlas)
local notation "W₀" => withField M (localizationFunctor.obj W)
local notation "E" => compatibleExtend d

set_option maxHeartbeats 800000 in
private theorem boundedPullback_parent_of_square
    (f : (Q).obj V.atlas ⟶ (localizedExtend d).obj ((Q).obj V.atlas))
    (m : V.atlas ⟶ W) (β : W ⟶ (E).obj W)
    (h : homMk (X := V₀) (Y := V₀) d f ≫ (fixedFieldAnalyticInclusion M).map ((Q).map m) =
      (fixedFieldAnalyticInclusion M).map ((Q).map m) ≫ homMk (X := W₀) (Y := W₀) d ((Q).map β))
    (j : W.presentation.atlas.Index)
    (hm : m.baseMap '' range (V.atlas.presentation.atlas.chart V.chart) ⊆
      range (W.presentation.atlas.chart j))
    (hβ : ChartAdmissible β j j) :
    letI := d.normedAlgebra
    ∀ s : W.presentation.atlas.algebra j,
      V.boundedPullback (homMk (X := V₀) (Y := V₀) d f) (m.pullback V.chart j hm s) =
        m.pullback V.chart j hm
          (β.pullback j j hβ (iota M M (W.presentation.atlas.algebra j) s)) := by
  let a : V₀ ⟶ V₀ := homMk (X := V₀) (Y := V₀) d f
  let α := V.strongRepresentative a
  have hα_map : (Q).map α = f := V.localizationFunctor_map_strongRepresentative a
  have hstrong : α ≫ (E).map m = m ≫ β := by
    apply strongSquare_of_homMk_square d m α β
    rw [hα_map]
    exact h
  let := d.normedAlgebra
  let hα := α.toStrongHom.image_chart_top V.chart (V.extended_contains d) V.chart
  let hEm : ((E).map m).baseMap '' range (((E).obj V.atlas).presentation.atlas.chart V.chart) ⊆
      range (((E).obj W).presentation.atlas.chart j) :=
    (AffinoidAtlasPresentation.GroundFieldExtension.admissible_iff M M
      m.toStrongHom m.compatible V.chart j).2 hm
  have hcomp {T U : M.CompatibleCategory.{u, v}} (p : V.atlas ⟶ T) (q : T ⟶ U)
      (t : T.presentation.atlas.Index) (w : U.presentation.atlas.Index)
      (hp : p.baseMap '' range (V.atlas.presentation.atlas.chart V.chart) ⊆
        range (T.presentation.atlas.chart t))
      (hq : q.baseMap '' range (T.presentation.atlas.chart t) ⊆ range (U.presentation.atlas.chart w)) :
      (p ≫ q).baseMap '' range (V.atlas.presentation.atlas.chart V.chart) ⊆
        range (U.presentation.atlas.chart w) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hq ⟨p.baseMap x, hp (mem_image_of_mem _ hx), rfl⟩
  have heq (p q : V.atlas ⟶ (E).obj W) (hpq : p = q)
      (hp : p.baseMap '' range (V.atlas.presentation.atlas.chart V.chart) ⊆
        range (((E).obj W).presentation.atlas.chart j))
      (hq : q.baseMap '' range (V.atlas.presentation.atlas.chart V.chart) ⊆
        range (((E).obj W).presentation.atlas.chart j)) :
      p.pullback V.chart j hp = q.pullback V.chart j hq := by
    subst q
    rfl
  let hleft := hcomp α ((E).map m) V.chart j hα hEm
  let hright := hcomp m β j j hm hβ
  have hpb :
      (α.pullback V.chart V.chart hα).comp (((E).map m).pullback V.chart j hEm) =
        (m.pullback V.chart j hm).comp (β.pullback j j hβ) :=
    (AffinoidAtlasPresentation.CompatibleStrongHom.comp_pullback α ((E).map m)
      V.chart V.chart j hα hEm hleft).symm.trans
      ((heq _ _ hstrong hleft hright).trans
        (AffinoidAtlasPresentation.CompatibleStrongHom.comp_pullback m β V.chart j j hm hβ hright))
  intro s
  have hs := congrArg (fun k => k (iota M M (W.presentation.atlas.algebra j) s)) hpb
  change α.pullback V.chart V.chart hα
      (map M M (m.pullback V.chart j hm) (iota M M (W.presentation.atlas.algebra j) s)) =
      m.pullback V.chart j hm (β.pullback j j hβ (iota M M (W.presentation.atlas.algebra j) s)) at hs
  rw [map_iota] at hs
  exact hs

private theorem boundedPullback_homMk_scalar
    (f : (Q).obj V.atlas ⟶ (localizedExtend d).obj ((Q).obj V.atlas)) (t : M) :
    V.boundedPullback (homMk (X := V₀) (Y := V₀) d f) (algebraMap M V.algebra t) =
      algebraMap M V.algebra (d t) := by
  let := d.normedAlgebra
  let a : V₀ ⟶ V₀ := homMk (X := V₀) (Y := V₀) d f
  let p := (V.strongRepresentative a).toStrongHom.pullbackAtTop V.chart
    (V.extended_contains d) V.chart
  change p (iota M M V.algebra (algebraMap M V.algebra t)) = algebraMap M V.algebra (d t)
  have hi : iota M M V.algebra (algebraMap M V.algebra t) =
      scalarMap M M V.algebra (d t) := (iota M M V.algebra).toAlgHom.commutes t
  exact (congrArg p hi).trans (p.toAlgHom.commutes (d t))

end PullbackSquare

set_option maxHeartbeats 1200000 in
private theorem boundedPullback_saturatedChart_parent
    (i : (S).presentation.atlas.Index) (σ : CoefficientAutomorphisms e) :
    letI := e.normedAlgebra
    let Q := fieldLocalization.{u, v} L
    let V := saturatedChartProbe B i
    let V₀ := withField L (Q.obj V.atlas)
    let W₀ := withField L (Q.obj B)
    let d := coefficientFieldMap σ
    let m := SemilinearAffinoidProbe.saturatedChartStrongInclusion B i
    let β := towerComparison e A d e (comp_coefficientFieldMap σ)
    let U := chartRepresentative.{u, v} e A i
    ∀ (f : V₀.space ⟶ (localizedExtend d).obj V₀.space)
      (_ : homMk (X := V₀) (Y := V₀) d f ≫ (fixedFieldAnalyticInclusion L).map (Q.map m) =
        (fixedFieldAnalyticInclusion L).map (Q.map m) ≫
          homMk (X := W₀) (Y := W₀) d (Q.map β))
      (s : chartAlgebra K L A.presentation.atlas U.index),
      V.boundedPullback (homMk d f) (U.domain.baseMap s) =
        U.domain.baseMap (coefficientHom K L (A.presentation.atlas.algebra U.index) σ s) := by
  intro Q V V₀ W₀ d m β U f hsquare s
  let := e.normedAlgebra
  let := d.normedAlgebra
  let j : A.presentation.atlas.Index := U.index
  let hparent := SemilinearAffinoidProbe.saturatedChartStrongInclusion_parent_admissible B i
  let htower := towerComparison_parent_admissible e A d e (comp_coefficientFieldMap σ) j
  have hpull := boundedPullback_parent_of_square V d f m β hsquare j hparent htower s
  rw [SemilinearAffinoidProbe.saturatedChartStrongInclusion_pullback_parent B i] at hpull
  exact hpull.trans (congrArg (fun x : chartAlgebra K L A.presentation.atlas j => U.domain.baseMap x)
    (towerComparison_pullback_coefficient e A σ j htower s))

private theorem eq_openDomainSectionMap (C : PresentedAffinoidAlgebra K) :
    letI := e.normedAlgebra
    ∀ {D : Domain L (algebra K L C)} (c : D.FiniteRationalCover)
      (g : domainCoverSectionOpenSubgroup K L C c ρ hρ)
      (p : BoundedRingHom D.algebra D.algebra),
      (∀ t : L, p (algebraMap L D.algebra t) = algebraMap L D.algebra ((ρ g).val t)) →
      (∀ s : algebra K L C, p (D.baseMap s) = D.baseMap (coefficientHom K L C (ρ g) s)) →
      p = openDomainSectionMap K L C c ρ hρ g := by
  let := e.normedAlgebra
  intro D c g p hscalar hparent
  let σ : domainCoverSectionSubgroup K L C c :=
    ⟨ρ g, (mem_domainCoverSectionOpenSubgroup K L C c ρ hρ g).mp g.property⟩
  exact semilinearDomainHom_ext K L C c σ p _
    hscalar (openDomainSectionMap_scalar K L C c ρ hρ g)
    (fun s => (hparent s).trans (domainSectionMap_baseMap K L C c σ s).symm)

private theorem eq_homMk_of_fieldMap_eq {X Y : SpaceOverField.{u, v}} (a : Y ⟶ X)
    (d : X.field ⟶ Y.field) (hd : fieldMap a = d) :
    ∃ f : Y.space ⟶ (localizedExtend.{u, v} d).obj X.space, a = homMk d f := by
  subst d
  exact ⟨analyticMap a, rfl⟩

/-- For the pullback of a left action on points the section estimate uses the
inverse element of the common open subgroup. -/
theorem eventually_saturatedChartSectionMap_inv (i : (S).presentation.atlas.Index)
    (s : (saturatedChartProbe B i).algebra) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (1 : saturatedChartSectionSubgroup e A ρ hρ i),
      ∀ x : BanachSpectrum (saturatedChartProbe B i).algebra,
        x (saturatedChartSectionMap e A ρ hρ i g⁻¹ s - s) ≤ ε := by
  let := e.normedAlgebra
  let J := saturatedChartSectionSubgroup e A ρ hρ i
  let : IsTopologicalGroup J :=
    Topology.IsInducing.subtypeVal.isTopologicalGroup (SubgroupClass.subtype J)
  let U := chartRepresentative e A i
  have h := eventually_spectral_displacement_le K L (A.presentation.atlas.algebra U.index)
    (Domain.finiteRationalCoverData U.domain) ρ hρ s hε
  have hinv : Tendsto (fun g : J => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa only [inv_one] using (continuous_inv.continuousAt (x := (1 : J))).tendsto
  exact hinv.eventually h

set_option maxHeartbeats 800000 in
/-- The full bounded identification on normalized charts implies the
near-identity criterion on every affinoid probe in the scalar extension. -/
theorem isContinuousSemilinearAction_of_saturatedChartPullbacks
    (h : ∀ (i : (S).presentation.atlas.Index) (g : saturatedChartSectionSubgroup e A ρ hρ i),
      let V := saturatedChartProbe B i
      ∃ b : Aut (withField L ((QL).obj V.atlas)),
        b.asIso.hom ≫ V.arrow =
          V.arrow ≫ (coefficientAnalyticAction e ((QK).obj A) (ρ g)).asIso.hom ∧
        V.boundedPullback b.asIso.hom = saturatedChartSectionMap e A ρ hρ i g⁻¹) :
    IsContinuousSemilinearAction ((coefficientAnalyticAction e ((QK).obj A)).comp ρ) := by
  intro U s ε hε
  change SemilinearAffinoidProbe (withField L ((QL).obj B)) at U
  obtain ⟨i, b, hb⟩ := SemilinearAffinoidProbe.exists_iso_saturatedChartProbe B U
  let V := saturatedChartProbe B i
  let m := SemilinearAffinoidProbe.liftProbeIso (U := U) (V := V) b
  have hm : (fixedFieldAnalyticInclusion L).map ((QL).map m.hom) ≫ V.arrow = U.arrow := by
    have hmap : (QL).map m.hom = b.hom :=
      SemilinearAffinoidProbe.localizationFunctor_map_liftProbeIso_hom (U := U) (V := V) b
    exact (congrArg (fun f : (QL).obj U.atlas ⟶ (QL).obj V.atlas =>
      (fixedFieldAnalyticInclusion L).map f ≫ V.arrow) hmap).trans hb
  let t := SemilinearAffinoidProbe.fixedFieldPullback (U := V) (V := U) m.inv s
  let J := saturatedChartSectionSubgroup e A ρ hρ i
  have hJ : Filter.map (Subtype.val : J → G) (𝓝 (1 : J)) = 𝓝 (1 : G) :=
    J.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq 1
  rw [← hJ, Filter.eventually_map]
  filter_upwards [eventually_saturatedChartSectionMap_inv e A ρ hρ i t hε] with g hg
  obtain ⟨a, ha, hp⟩ := h i g
  apply SemilinearAffinoidProbe.isNearIdentity_of_iso m hm a ha s
  rw [hp]
  exact hg

private theorem square_of_eq {C : Type*} [Category C] {X Y : C}
    {a : X ⟶ X} {b b' : Y ⟶ Y} {m m' : X ⟶ Y}
    (hm : m = m') (hb : b = b') (h : a ≫ m' = m' ≫ b') :
    a ≫ m = m ≫ b := by
  subst m'
  subst b'
  exact h

set_option maxHeartbeats 400000 in
private theorem homMk_coefficientTower (τ : CoefficientAutomorphisms e) :
    let d := coefficientFieldMap τ⁻¹
    let W₀ := withField L ((QL).obj B)
    homMk (X := W₀) (Y := W₀) d ((QL).map
      (towerComparison e A d e (comp_coefficientFieldMap τ⁻¹))) =
        coefficientLift e ((QK).obj A) τ := by
  intro d W₀
  have h := localizationFunctor_map_coefficientTower e A τ
  exact (congrArg (fun f : W₀.space ⟶ (localizedExtend d).obj W₀.space =>
    homMk (X := W₀) (Y := W₀) d f) h).trans (coefficientLift_eq_homMk e ((QK).obj A) τ).symm

set_option maxHeartbeats 400000 in
private theorem fixedField_map_saturatedChartStrongInclusion (i : (S).presentation.atlas.Index) :
    (fixedFieldAnalyticInclusion L).map ((QL).map
        (SemilinearAffinoidProbe.saturatedChartStrongInclusion B i)) =
      (saturatedChartProbe B i).arrow :=
  congrArg (fixedFieldAnalyticInclusion L).map
    (SemilinearAffinoidProbe.localizationFunctor_map_saturatedChartStrongInclusion B i)

set_option maxHeartbeats 300000 in
private theorem saturatedChart_restrictionSquare
    (i : (S).presentation.atlas.Index) (τ : CoefficientAutomorphisms e) :
    let Q := fieldLocalization.{u, v} L
    let V := saturatedChartProbe B i
    let V₀ := withField L (Q.obj V.atlas)
    let d := coefficientFieldMap τ⁻¹
    let m := SemilinearAffinoidProbe.saturatedChartStrongInclusion B i
    let β := towerComparison e A d e (comp_coefficientFieldMap τ⁻¹)
    let W₀ := withField L (Q.obj B)
    ∀ (f : V₀.space ⟶ (localizedExtend d).obj V₀.space),
      homMk (X := V₀) (Y := V₀) d f ≫ V.arrow =
        V.arrow ≫ coefficientLift e ((QK).obj A) τ →
      homMk (X := V₀) (Y := V₀) d f ≫ (fixedFieldAnalyticInclusion L).map (Q.map m) =
        (fixedFieldAnalyticInclusion L).map (Q.map m) ≫
          homMk (X := W₀) (Y := W₀) d (Q.map β) := by
  intro Q V V₀ d m β W₀ f h
  exact square_of_eq (fixedField_map_saturatedChartStrongInclusion e A i)
    (homMk_coefficientTower e A τ) h

set_option maxHeartbeats 800000 in
private theorem boundedPullback_homMk_eq_saturatedChartSectionMap
    (i : (S).presentation.atlas.Index) (g : saturatedChartSectionSubgroup e A ρ hρ i) :
    let Q := fieldLocalization.{u, v} L
    let V := saturatedChartProbe B i
    let V₀ := withField L (Q.obj V.atlas)
    let σ := (ρ g.val)⁻¹
    let d := coefficientFieldMap σ
    ∀ (f : V₀.space ⟶ (localizedExtend d).obj V₀.space),
      homMk (X := V₀) (Y := V₀) d f ≫ V.arrow =
        V.arrow ≫ coefficientLift e ((QK).obj A) (ρ g) →
      V.boundedPullback (homMk d f) = saturatedChartSectionMap e A ρ hρ i g⁻¹ := by
  intro Q V V₀ σ d f h
  have hsquare := saturatedChart_restrictionSquare e A i (ρ g.val) f h
  let a := A.presentation.atlas
  let U := chartRepresentative e A i
  let j : A.presentation.atlas.Index := U.index
  let := e.normedAlgebra
  let := d.normedAlgebra
  let c := Domain.finiteRationalCoverData U.domain
  let q : domainCoverSectionOpenSubgroup K L (a.algebra j) c ρ hρ := g⁻¹
  have hσ : σ = ρ q.val := (map_inv ρ g.val).symm
  let p : BoundedRingHom U.algebra U.algebra := V.boundedPullback (homMk d f)
  have hscalar (t : L) :
      p (algebraMap L U.algebra t) = algebraMap L U.algebra ((ρ q).val t) :=
    (boundedPullback_homMk_scalar V d f t).trans
      (congrArg (fun γ : CoefficientAutomorphisms e => algebraMap L U.algebra (γ.val t)) hσ)
  have hparent (s : chartAlgebra K L a j) :
      p (U.domain.baseMap s) = U.domain.baseMap (coefficientHom K L (a.algebra j) (ρ q) s) :=
    (boundedPullback_saturatedChart_parent e A i σ f hsquare s).trans
      (congrArg (fun γ => U.domain.baseMap (coefficientHom K L (a.algebra j) γ s)) hσ)
  exact eq_openDomainSectionMap e ρ hρ (a.algebra j) (D := U.domain) c q p hscalar hparent

include hρ in
set_option maxHeartbeats 400000 in
/-- A scalar action with continuous coefficient orbits satisfies the
semilinear continuity test on every affinoid probe of the extended space. -/
theorem isContinuousSemilinearAction_coefficientAnalyticAction :
    IsContinuousSemilinearAction ((coefficientAnalyticAction e ((QK).obj A)).comp ρ) := by
  apply isContinuousSemilinearAction_of_saturatedChartPullbacks e A ρ hρ
  intro i g
  let V := saturatedChartProbe B i
  let X := (QK).obj A
  let σ := ρ g.val
  obtain ⟨b, hb, hfield⟩ := V.exists_restriction (coefficientAnalyticAction e X σ)
    (saturatedChartProbe_image_coefficientLift e A ρ hρ i g)
  refine ⟨b, hb, ?_⟩
  let d := coefficientFieldMap σ⁻¹
  obtain ⟨f, hf⟩ := eq_homMk_of_fieldMap_eq b.asIso.hom d
    (hfield.trans (fieldMap_coefficientLift e X σ))
  have hcomp := (congrArg (· ≫ V.arrow) hf).symm.trans hb
  exact (congrArg V.boundedPullback hf).trans
    (boundedPullback_homMk_eq_saturatedChartSectionMap e A ρ hρ i g f hcomp)

end Langlands.Analytic.SpaceOverField
