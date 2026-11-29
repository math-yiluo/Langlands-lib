import Langlands.Geometry.Analytic.GroundFieldExtensionTopChartPullbacks
import Langlands.Geometry.Analytic.GroundFieldExtensionGluedChartSystem
import Langlands.Geometry.Analytic.FibreProductChartSystem
import Mathlib.Topology.Homeomorph.Quotient

/-! # Scalar extension of the bounded fibre-product pair charts -/

noncomputable section

universe u u' v w w'

namespace Langlands.Analytic.AffinoidChartSystem

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (D : AffinoidChartSystem.{u, w} K) (E : AffinoidChartSystem.{u, w'} K)
  (e : D.Index ≃ E.Index)
  (H : ∀ i, BanachSpectrum (D.algebra i) ≃ₜ BanachSpectrum (E.algebra (e i)))

private def sumHomeomorphOfCharts :
    (Σ i, BanachSpectrum (D.algebra i)) ≃ₜ (Σ j, BanachSpectrum (E.algebra j)) where
  toEquiv := Equiv.sigmaCongr e (fun i => (H i).toEquiv)
  continuous_toFun := continuous_sigma fun i =>
    (continuous_sigmaMk (σ := fun j => BanachSpectrum (E.algebra j))).comp (H i).continuous
  continuous_invFun := by
    apply continuous_sigma
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    have hc : Continuous (fun x : BanachSpectrum (E.algebra (e i)) =>
        (⟨i, (H i).symm x⟩ : Σ k, BanachSpectrum (D.algebra k))) :=
      (continuous_sigmaMk (σ := fun k => BanachSpectrum (D.algebra k))).comp (H i).symm.continuous
    refine hc.congr fun x => ?_
    apply (Equiv.sigmaCongr (β₂ := fun j => BanachSpectrum (E.algebra j)) e (fun k => (H k).toEquiv)).injective
    exact (congrArg (Sigma.mk (β := fun j => BanachSpectrum (E.algebra j)) (e i))
      (Homeomorph.apply_symm_apply _ _)).trans
      (Equiv.apply_symm_apply _ _).symm

private def quotientHomeomorphOfCharts
    (h : ∀ i j x y, D.Glued i x j y ↔ E.Glued (e i) (H i x) (e j) (H j y)) :
    D.Space ≃ₜ E.Space :=
  Homeomorph.Quotient.congr (sumHomeomorphOfCharts D E e H) fun x y => h x.1 y.1 x.2 y.2

private theorem quotientHomeomorphOfCharts_chart
    (h : ∀ i j x y, D.Glued i x j y ↔ E.Glued (e i) (H i x) (e j) (H j y))
    (i : D.Index) (x : BanachSpectrum (D.algebra i)) :
    quotientHomeomorphOfCharts D E e H h (D.chart i x) = E.chart (e i) (H i x) :=
  rfl

end Langlands.Analytic.AffinoidChartSystem

namespace Langlands.Analytic.FibreProduct

open _root_.CategoryTheory Limits Set PresentedAffinoidAlgebra AffinoidAtlasPresentation

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : AffinoidAtlasPresentation.{u, v, w} K}
  (f : CompatibleStrongHom A C) (g : CompatibleStrongHom B C)

/-- The algebra of a pair represents the same bounded pushout over every
chart that contains the images of both members of the pair. -/
theorem pair_isPushout (p : PairIndex f g) (k : C.atlas.Index)
    (hk : IsCommonBase f g p.val.1 p.val.2 k) :
    IsPushout (Z := C.atlas.algebra k) (X := A.atlas.algebra p.val.1)
      (Y := B.atlas.algebra p.val.2) (P := algebra f g p)
      (f.pullback p.val.1 k hk.1) (g.pullback p.val.2 k hk.2) (leftMap f g p) (rightMap f g p) := by
  apply isPushout_of_existsUnique (condition f g p hk)
  intro R a b hab
  exact AffinoidPushout.existsUnique_lift (leftBase f g p) (rightBase f g p) R a b
    (condition_of_isCommonBase hk (isCommonBase_base f g p) a b hab)

namespace GroundFieldExtension

open AffinoidAtlasPresentation.GroundFieldExtension (compatibleMap admissible_iff)
open IndexedAffinoidAtlas.GroundFieldExtension (range_chart_subset_iff)
open PresentedAffinoidAlgebra.GroundFieldExtension (isPushout_map map map_comp)

variable (L : Type u') [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]

local notation "F" => compatibleMap K L f
local notation "G" => compatibleMap K L g

/-- The common-base condition is unchanged at each retained triple of charts. -/
theorem isCommonBase_iff (i : A.atlas.Index) (j : B.atlas.Index) (k : C.atlas.Index) :
    IsCommonBase (F) (G) i j k ↔ IsCommonBase f g i j k :=
  and_congr (admissible_iff K L f.toStrongHom f.compatible i k)
    (admissible_iff K L g.toStrongHom g.compatible j k)

/-- Scalar extension identifies the actual index types of admissible pairs. -/
def pairIndexEquiv : PairIndex f g ≃ PairIndex (F) (G) := by
  change {p : A.atlas.Index × B.atlas.Index // ∃ k, IsCommonBase f g p.1 p.2 k} ≃
    {p : A.atlas.Index × B.atlas.Index // ∃ k, IsCommonBase (F) (G) p.1 p.2 k}
  exact Equiv.subtypeEquivRight fun p => exists_congr fun k => (isCommonBase_iff f g L p.1 p.2 k).symm

@[simp]
theorem pairIndexEquiv_val (p : PairIndex f g) : (pairIndexEquiv f g L p).val = p.val := rfl

/-- The pair comparison preserves and reflects componentwise containment. -/
theorem pairIndexEquiv_sub_iff (p q : PairIndex f g) :
    Sub (F) (G) (pairIndexEquiv f g L p) (pairIndexEquiv f g L q) ↔ Sub f g p q :=
  and_congr (range_chart_subset_iff K L A.atlas p.val.1 q.val.1)
    (range_chart_subset_iff K L B.atlas p.val.2 q.val.2)

variable (p : PairIndex f g)

local notation "pL" => pairIndexEquiv f g L p
local notation "ext" => PresentedAffinoidAlgebra.GroundFieldExtension.algebra K L

private theorem extendedPair_isPushout :
    IsPushout (Z := (ext) (C.atlas.algebra (base f g p)))
      (X := (ext) (A.atlas.algebra p.val.1)) (Y := (ext) (B.atlas.algebra p.val.2))
      (P := algebra (F) (G) (pL)) (map K L (leftBase f g p)) (map K L (rightBase f g p))
      (leftMap (F) (G) (pL)) (rightMap (F) (G) (pL)) := by
  let k := base f g p
  have hk : IsCommonBase (F) (G) p.val.1 p.val.2 k :=
    (isCommonBase_iff f g L p.val.1 p.val.2 k).mpr (isCommonBase_base f g p)
  exact pair_isPushout (F) (G) (pL) k hk

/-- The extended original pair algebra and the new pair algebra are
isomorphic as presented affinoid algebras with bounded maps. -/
def pairAlgebraIso : (ext) (algebra f g p) ≅ algebra (F) (G) (pL) :=
  (isPushout_map L (AffinoidPushout.isPushout (leftBase f g p) (rightBase f g p))).isoIsPushout
    _ _ (extendedPair_isPushout f g L p)

@[simp]
theorem map_leftMap_comp_pairAlgebraIso :
    (pairAlgebraIso f g L p).hom.comp (map K L (leftMap f g p)) = leftMap (F) (G) (pL) :=
  IsPushout.inl_isoIsPushout_hom _ _
    (isPushout_map L (AffinoidPushout.isPushout (leftBase f g p) (rightBase f g p)))
    (extendedPair_isPushout f g L p)

@[simp]
theorem map_rightMap_comp_pairAlgebraIso :
    (pairAlgebraIso f g L p).hom.comp (map K L (rightMap f g p)) = rightMap (F) (G) (pL) :=
  IsPushout.inr_isoIsPushout_hom _ _
    (isPushout_map L (AffinoidPushout.isPushout (leftBase f g p) (rightBase f g p)))
    (extendedPair_isPushout f g L p)

/-- The isomorphisms intertwine the full bounded restriction maps of pairs. -/
theorem pairAlgebraIso_naturality (q : PairIndex f g) (h : Sub f g p q) :
    (pairAlgebraIso f g L p).hom.comp (map K L (restriction f g p q h)) =
      (restriction (F) (G) (pL) (pairIndexEquiv f g L q) ((pairIndexEquiv_sub_iff f g L p q).mpr h)).comp
        (pairAlgebraIso f g L q).hom := by
  let hq := isPushout_map L (AffinoidPushout.isPushout (leftBase f g q) (rightBase f g q))
  let hL := (pairIndexEquiv_sub_iff f g L p q).mpr h
  let r := restriction (F) (G) (pL) (pairIndexEquiv f g L q) hL
  apply hq.hom_ext
  · change ((pairAlgebraIso f g L p).hom.comp (map K L (restriction f g p q h))).comp
      (map K L (leftMap f g q)) =
        (r.comp (pairAlgebraIso f g L q).hom).comp (map K L (leftMap f g q))
    rw [BoundedAlgHom.comp_assoc, ← map_comp, restriction_comp_leftMap, map_comp,
      ← BoundedAlgHom.comp_assoc, map_leftMap_comp_pairAlgebraIso,
      BoundedAlgHom.comp_assoc, map_leftMap_comp_pairAlgebraIso]
    exact (restriction_comp_leftMap (F) (G) (pL) (pairIndexEquiv f g L q) hL).symm
  · change ((pairAlgebraIso f g L p).hom.comp (map K L (restriction f g p q h))).comp
      (map K L (rightMap f g q)) =
        (r.comp (pairAlgebraIso f g L q).hom).comp (map K L (rightMap f g q))
    rw [BoundedAlgHom.comp_assoc, ← map_comp, restriction_comp_rightMap, map_comp,
      ← BoundedAlgHom.comp_assoc, map_rightMap_comp_pairAlgebraIso,
      BoundedAlgHom.comp_assoc, map_rightMap_comp_pairAlgebraIso]
    exact (restriction_comp_rightMap (F) (G) (pL) (pairIndexEquiv f g L q) hL).symm

local notation "D" => AffinoidChartSystem.extendGroundField (chartSystem f g) L
local notation "E" => chartSystem (F) (G)

private def boundedEquivOfIso {R S : PresentedAffinoidAlgebra L} (e : R ≅ S) : BoundedAlgEquiv L R S :=
  BoundedAlgEquiv.ofHomInv e.hom e.inv
    (fun a => congrArg (fun h : BoundedAlgHom L R R => h a) e.hom_inv_id)
    (fun b => congrArg (fun h : BoundedAlgHom L S S => h b) e.inv_hom_id)

/-- The pair algebra comparison induces the original-to-new comparison
on actual spectra. -/
def pairSpectrumHomeomorph : BanachSpectrum ((D).algebra p) ≃ₜ BanachSpectrum ((E).algebra (pL)) :=
  (boundedEquivOfIso L (pairAlgebraIso f g L p)).spectrumHomeomorph.symm

private theorem pairSpectrumHomeomorph_symm_pull (q : PairIndex f g) (h : Sub f g p q)
    (x : BanachSpectrum ((E).algebra (pL))) :
    (pairSpectrumHomeomorph f g L q).symm ((E).pull ((pairIndexEquiv_sub_iff f g L p q).mpr h) x) =
      (D).pull h ((pairSpectrumHomeomorph f g L p).symm x) := by
  apply BanachSpectrum.ext
  intro b
  exact congrArg (fun r : BoundedAlgHom L ((D).algebra q) ((E).algebra (pL)) => x (r b))
    (pairAlgebraIso_naturality f g L p q h).symm

/-- The component homeomorphisms commute with every retained subpair
restriction on points. -/
theorem pairSpectrumHomeomorph_pull (q : PairIndex f g) (h : Sub f g p q)
    (x : BanachSpectrum ((D).algebra p)) :
    pairSpectrumHomeomorph f g L q ((D).pull h x) =
      (E).pull ((pairIndexEquiv_sub_iff f g L p q).mpr h) (pairSpectrumHomeomorph f g L p x) := by
  apply (pairSpectrumHomeomorph f g L q).symm.injective
  rw [Homeomorph.symm_apply_apply, pairSpectrumHomeomorph_symm_pull, Homeomorph.symm_apply_apply]

private theorem pairGlued_iff (q : PairIndex f g)
    (x : BanachSpectrum ((D).algebra p)) (y : BanachSpectrum ((D).algebra q)) :
    (D).Glued p x q y ↔
      (E).Glued (pL) (pairSpectrumHomeomorph f g L p x)
        (pairIndexEquiv f g L q) (pairSpectrumHomeomorph f g L q y) := by
  constructor
  · rintro ⟨r, hrp, hrq, z, hzx, hzy⟩
    refine ⟨pairIndexEquiv f g L r, (pairIndexEquiv_sub_iff f g L r p).mpr hrp,
      (pairIndexEquiv_sub_iff f g L r q).mpr hrq, pairSpectrumHomeomorph f g L r z, ?_, ?_⟩
    · exact (pairSpectrumHomeomorph_pull f g L r p hrp z).symm.trans
        (congrArg (pairSpectrumHomeomorph f g L p) hzx)
    · exact (pairSpectrumHomeomorph_pull f g L r q hrq z).symm.trans
        (congrArg (pairSpectrumHomeomorph f g L q) hzy)
  · rintro ⟨r, hrp, hrq, z, hzx, hzy⟩
    obtain ⟨r, rfl⟩ := (pairIndexEquiv f g L).surjective r
    let hp := (pairIndexEquiv_sub_iff f g L r p).mp hrp
    let hq := (pairIndexEquiv_sub_iff f g L r q).mp hrq
    refine ⟨r, hp, hq, (pairSpectrumHomeomorph f g L r).symm z, ?_, ?_⟩
    · exact (pairSpectrumHomeomorph_symm_pull f g L r p hp z).symm.trans
        ((congrArg (pairSpectrumHomeomorph f g L p).symm hzx).trans (Homeomorph.symm_apply_apply _ _))
    · exact (pairSpectrumHomeomorph_symm_pull f g L r q hq z).symm.trans
        ((congrArg (pairSpectrumHomeomorph f g L q).symm hzy).trans (Homeomorph.symm_apply_apply _ _))

/-- Scalar extension of the entire pair-chart gluing is the pair-chart
gluing of the scalar-extended compatible maps. -/
def pairQuotientHomeomorph : (D).Space ≃ₜ (E).Space :=
  AffinoidChartSystem.quotientHomeomorphOfCharts (D) (E) (pairIndexEquiv f g L)
    (pairSpectrumHomeomorph f g L) (pairGlued_iff f g L)

@[simp]
theorem pairQuotientHomeomorph_chart (x : BanachSpectrum ((D).algebra p)) :
    pairQuotientHomeomorph f g L ((D).chart p x) =
      (E).chart (pL) (pairSpectrumHomeomorph f g L p x) :=
  AffinoidChartSystem.quotientHomeomorphOfCharts_chart (D) (E) (pairIndexEquiv f g L)
    (pairSpectrumHomeomorph f g L) (pairGlued_iff f g L) p x

/-- The comparison gives a continuous projection from the new fibre-product
chart quotient to the original fibre-product chart quotient. -/
def pairProjection : C((E).Space, (chartSystem f g).Space) :=
  ((chartSystem f g).extensionProjection L).comp
    ⟨(pairQuotientHomeomorph f g L).symm, (pairQuotientHomeomorph f g L).symm.continuous⟩

/-- Each retained pair range is the full inverse image of the original pair
range for the projection of the actual glued quotients. -/
theorem range_chart_pairProjection :
    range ((E).chart (pL)) = pairProjection f g L ⁻¹' range ((chartSystem f g).chart p) := by
  let e := pairQuotientHomeomorph f g L
  have he : e ⁻¹' range ((E).chart (pL)) = range ((D).chart p) := by
    ext y
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨s, rfl⟩ := (pairSpectrumHomeomorph f g L p).surjective x
      exact ⟨s, e.injective ((pairQuotientHomeomorph_chart f g L p s).trans hx)⟩
    · rintro ⟨s, rfl⟩
      exact ⟨pairSpectrumHomeomorph f g L p s, (pairQuotientHomeomorph_chart f g L p s).symm⟩
  apply e.surjective.preimage_injective
  refine he.trans (((chartSystem f g).range_chart_extendGroundField L p).trans ?_)
  ext y
  change _ ↔ (chartSystem f g).extensionProjection L (e.symm (e y)) ∈ range ((chartSystem f g).chart p)
  rw [e.symm_apply_apply]
  rfl

open PresentedAffinoidAlgebra.GroundFieldExtension (spectrumProjection spectrumProjection_naturality)

omit [CompleteSpace K] in
private theorem spectrumProjection_of_leg {R Q : PresentedAffinoidAlgebra K}
    (a : BoundedAlgHom K R Q) {S : PresentedAffinoidAlgebra L} (e : (ext) Q ≅ S)
    (b : BoundedAlgHom L ((ext) R) S) (h : e.hom.comp (map K L a) = b)
    (t : BanachSpectrum ((ext) Q)) :
    spectrumProjection K L R (BanachSpectrum.comap b.toBoundedRingHom
      ((boundedEquivOfIso L e).spectrumHomeomorph.symm t)) =
      BanachSpectrum.comap a.toBoundedRingHom (spectrumProjection K L Q t) := by
  subst b
  let H := (boundedEquivOfIso L e).spectrumHomeomorph
  change spectrumProjection K L R
    (BanachSpectrum.comap (map K L a).toBoundedRingHom (H (H.symm t))) = _
  rw [Homeomorph.apply_symm_apply]
  exact spectrumProjection_naturality K L a t

/-- The comparison commutes with the first actual point projection. -/
theorem fst_pairProjection (y : (E).Space) :
    fst f g (pairProjection f g L y) =
      IndexedAffinoidAtlas.GroundFieldExtension.projection K L A.atlas (fst (F) (G) y) := by
  let e := pairQuotientHomeomorph f g L
  obtain ⟨x, rfl⟩ := e.surjective y
  change fst f g ((chartSystem f g).extensionProjection L (e.symm (e x))) = _
  rw [e.symm_apply_apply]
  obtain ⟨p, t, rfl⟩ := (D).exists_chart x
  let q := pairIndexEquiv f g L p
  let s := pairSpectrumHomeomorph f g L p t
  let π := IndexedAffinoidAtlas.GroundFieldExtension.projection K L A.atlas
  have h₁ := (congrArg (fst f g) ((chartSystem f g).extensionProjection_chart L p t)).trans
    (fst_chart f g p (spectrumProjection K L (algebra f g p) t))
  have h₂ := (congrArg (fun z => π (fst (F) (G) z)) (pairQuotientHomeomorph_chart f g L p t)).trans
    ((congrArg π (fst_chart (F) (G) q s)).trans
      (IndexedAffinoidAtlas.GroundFieldExtension.projection_chart K L A.atlas p.val.1 (leftPoint (F) (G) q s)))
  have h₃ := spectrumProjection_of_leg L (leftMap f g p) (pairAlgebraIso f g L p) _
    (map_leftMap_comp_pairAlgebraIso f g L p) t
  exact h₁.trans ((congrArg (A.atlas.chart p.val.1) h₃.symm).trans h₂.symm)

/-- The comparison commutes with the second actual point projection. -/
theorem snd_pairProjection (y : (E).Space) :
    snd f g (pairProjection f g L y) =
      IndexedAffinoidAtlas.GroundFieldExtension.projection K L B.atlas (snd (F) (G) y) := by
  let e := pairQuotientHomeomorph f g L
  obtain ⟨x, rfl⟩ := e.surjective y
  change snd f g ((chartSystem f g).extensionProjection L (e.symm (e x))) = _
  rw [e.symm_apply_apply]
  obtain ⟨p, t, rfl⟩ := (D).exists_chart x
  let q := pairIndexEquiv f g L p
  let s := pairSpectrumHomeomorph f g L p t
  let π := IndexedAffinoidAtlas.GroundFieldExtension.projection K L B.atlas
  have h₁ := (congrArg (snd f g) ((chartSystem f g).extensionProjection_chart L p t)).trans
    (snd_chart f g p (spectrumProjection K L (algebra f g p) t))
  have h₂ := (congrArg (fun z => π (snd (F) (G) z)) (pairQuotientHomeomorph_chart f g L p t)).trans
    ((congrArg π (snd_chart (F) (G) q s)).trans
      (IndexedAffinoidAtlas.GroundFieldExtension.projection_chart K L B.atlas p.val.2 (rightPoint (F) (G) q s)))
  have h₃ := spectrumProjection_of_leg L (rightMap f g p) (pairAlgebraIso f g L p) _
    (map_rightMap_comp_pairAlgebraIso f g L p) t
  exact h₁.trans ((congrArg (B.atlas.chart p.val.2) h₃.symm).trans h₂.symm)

end GroundFieldExtension

end Langlands.Analytic.FibreProduct
