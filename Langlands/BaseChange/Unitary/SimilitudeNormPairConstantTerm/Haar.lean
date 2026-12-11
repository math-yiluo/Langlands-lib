import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Radical
import Langlands.Group.GL.LocalFieldTopology

/-! # Haar measures on the radicals of a standard parabolic similitude group

The Haar measure on the upper unitriangular similitudes giving their integral points
volume one is the image, under multiplication, of the product of the corresponding
Haar measures on the Levi Borel radical and on the parabolic radical. Consequently the
modulus of a diagonal similitude on the upper unitriangular radical is the product of
its moduli on the two factors. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology TopologicalSpace Langlands.Shimura
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

universe u v r

section Generic

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A compact open level, as a compact set with nonempty interior. -/
def levelPositiveCompacts (K : CompactOpenLevel G) : PositiveCompacts G where
  carrier := K.subgroup
  isCompact' := K.isCompact
  interior_nonempty' := by
    change (interior (K.openSubgroup : Set G)).Nonempty
    rw [K.openSubgroup.isOpen.interior_eq]
    exact ⟨1, K.subgroup.one_mem⟩

/-- The intersection of a compact open level with a closed subgroup. -/
def levelOfClosedSubgroup (K : CompactOpenLevel G) (H : Subgroup G)
    (hc : IsClosed (H : Set G)) : CompactOpenLevel H where
  openSubgroup := K.openSubgroup.comap H.subtype continuous_subtype_val
  isCompact := (show IsClosedEmbedding (Subtype.val : H → G) from
    ⟨IsEmbedding.subtypeVal, by simpa using hc⟩).isCompact_preimage K.isCompact

theorem mem_levelOfClosedSubgroup_iff (K : CompactOpenLevel G) (H : Subgroup G)
    (hc : IsClosed (H : Set G)) (x : H) :
    x ∈ (levelOfClosedSubgroup K H hc).subgroup ↔ x.val ∈ K.subgroup := Iff.rfl

variable [IsTopologicalGroup G]

/-- Conjugation by an element normalizing a subgroup, as a topological automorphism of
the subgroup. -/
def normalizerConj (H : Subgroup G) (g : Subgroup.normalizer (H : Set G)) : H ≃ₜ* H := by
  let c : H ≃* H :=
    { toFun := fun x => ⟨g.val * x.val * g.val⁻¹,
        (Subgroup.mem_normalizer_iff.1 g.property x.val).1 x.property⟩
      invFun := fun x => ⟨g.val⁻¹ * x.val * g.val,
        (Subgroup.mem_normalizer_iff''.1 g.property x.val).1 x.property⟩
      left_inv := fun x => Subtype.ext (show g.val⁻¹ * (g.val * x.val * g.val⁻¹) * g.val = _ by group)
      right_inv := fun x => Subtype.ext (show g.val * (g.val⁻¹ * x.val * g.val) * g.val⁻¹ = _ by group)
      map_mul' := fun x y => Subtype.ext (show
        g.val * (x.val * y.val) * g.val⁻¹ =
          (g.val * x.val * g.val⁻¹) * (g.val * y.val * g.val⁻¹) by group) }
  refine ⟨c, ?_, ?_⟩
  · exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  · exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

theorem normalizerConj_apply (H : Subgroup G) (g : Subgroup.normalizer (H : Set G)) (x : H) :
    (normalizerConj H g x).val = g.val * x.val * g.val⁻¹ := rfl

/-- Conjugation by a product is the composite of the conjugations. -/
theorem normalizerConj_mul (H : Subgroup G) (g h : Subgroup.normalizer (H : Set G)) :
    normalizerConj H (g * h) = (normalizerConj H h).trans (normalizerConj H g) := by
  ext x
  change (g.val * h.val) * x.val * (g.val * h.val)⁻¹ = g.val * (h.val * x.val * h.val⁻¹) * g.val⁻¹
  group

end Generic

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (D : UnramifiedUnitaryDatum.{u, v} n)

theorem secondCountableTopology_units : SecondCountableTopology D.H := by
  let (w : D.W) : SecondCountableTopology (D.B w) :=
    Langlands.LocalFieldTopology.secondCountableTopology _
  let (w : D.W) : SecondCountableTopology (Matrix (Fin n) (Fin n) (D.B w)) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → D.B w))
  let : SecondCountableTopology D.R := inferInstanceAs (SecondCountableTopology (∀ w : D.W,
    Matrix (Fin n) (Fin n) (D.B w)))
  let : SecondCountableTopology D.Rᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

end UnramifiedUnitaryDatum

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n) (P : StandardLeviShape C.unitary)

theorem isClosed_coe_N : IsClosed (C.N : Set C.G) :=
  GeneralLinear.UpperUnipotent.isClosed.preimage C.continuous_linearMatrix

theorem isClosed_coe_leviBorelRadical : IsClosed (C.leviBorelRadical P : Set C.G) :=
  (C.isClosed_coe_N).inter (C.isClosed_standardLevi P)

theorem mem_K_iff [IsTopologicalRing S] [T2Space S] [NeZero n] (g : C.G) :
    g ∈ C.K.subgroup ↔
      (C.matrixUnit g).val ∈ C.unitary.order ∧ (C.matrixUnit g)⁻¹.val ∈ C.unitary.order :=
  Iff.rfl

theorem parabolicLevi_mem_K [IsTopologicalRing S] [T2Space S] [NeZero n]
    (g : C.standardParabolic P) (hg : g.val ∈ C.K.subgroup) :
    (C.parabolicLevi P g).val ∈ C.K.subgroup :=
  ⟨P.blockDiag_mem_order hg.1, P.blockDiag_mem_order hg.2⟩

/-- Diagonal similitudes normalize the Levi Borel radical. -/
theorem torus_mem_normalizer_leviBorelRadical [IsTopologicalRing S] [T2Space S] [NeZero n]
    (t : C.T) :
    t.val ∈ Subgroup.normalizer (C.leviBorelRadical P : Set C.G) := by
  have htM : t.val ∈ C.standardLevi P := C.torus_le_standardLevi P t.property
  have hconj (s : C.T) (x : C.G) (hx : x ∈ C.leviBorelRadical P) :
      s.val * x * s.val⁻¹ ∈ C.leviBorelRadical P :=
    ⟨(C.torusConj s ⟨x, hx.1⟩).property,
      (C.standardLevi P).mul_mem ((C.standardLevi P).mul_mem
        (C.torus_le_standardLevi P s.property) hx.2)
        (inv_mem (C.torus_le_standardLevi P s.property))⟩
  refine Subgroup.mem_normalizer_iff.2 fun x => ⟨hconj t x, fun hx => ?_⟩
  have h := hconj t⁻¹ _ hx
  have he : (t⁻¹ : C.T).val * (t.val * x * t.val⁻¹) * (t⁻¹ : C.T).val⁻¹ = x := by
    rw [Subgroup.coe_inv, inv_inv]
    group
  rwa [he] at h

/-- Levi elements normalize the parabolic radical. -/
theorem conj_mem_parabolicRadical [IsTopologicalRing S] [T2Space S] [NeZero n]
    {m g : C.G} (hm : m ∈ C.standardLevi P) (hg : g ∈ C.parabolicRadical P) :
    m * g * m⁻¹ ∈ C.parabolicRadical P := by
  have hmP := C.standardLevi_le_standardParabolic P hm
  have hgP := C.parabolicRadical_le_standardParabolic P hg
  rw [C.mem_parabolicRadical_iff_parabolicLevi]
  refine ⟨(C.standardParabolic P).mul_mem ((C.standardParabolic P).mul_mem hmP hgP)
    (inv_mem hmP), ?_⟩
  have he : (⟨m * g * m⁻¹, (C.standardParabolic P).mul_mem
      ((C.standardParabolic P).mul_mem hmP hgP) (inv_mem hmP)⟩ : C.standardParabolic P) =
      ⟨m, hmP⟩ * ⟨g, hgP⟩ * (⟨m, hmP⟩)⁻¹ := rfl
  rw [he, map_mul, map_mul, map_inv, C.parabolicLevi_of_mem_parabolicRadical P hg, mul_one,
    mul_inv_cancel]

theorem mem_normalizer_parabolicRadical [IsTopologicalRing S] [T2Space S] [NeZero n]
    {m : C.G} (hm : m ∈ C.standardLevi P) :
    m ∈ Subgroup.normalizer (C.parabolicRadical P : Set C.G) := by
  refine Subgroup.mem_normalizer_iff.2 fun x => ⟨C.conj_mem_parabolicRadical P hm, fun hx => ?_⟩
  have h := C.conj_mem_parabolicRadical P (inv_mem hm) hx
  have he : m⁻¹ * (m * x * m⁻¹) * m⁻¹⁻¹ = x := by group
  rwa [he] at h

section Instances

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

instance secondCountableTopology_G : SecondCountableTopology C.G := by
  have := C.unitary.secondCountableTopology_units
  exact C.isClosedEmbedding_matrixUnit.isEmbedding.secondCountableTopology

instance locallyCompactSpace_N : LocallyCompactSpace C.N :=
  C.isClosed_coe_N.locallyCompactSpace

instance locallyCompactSpace_leviBorelRadical : LocallyCompactSpace (C.leviBorelRadical P) :=
  (C.isClosed_coe_leviBorelRadical P).locallyCompactSpace

instance locallyCompactSpace_parabolicRadical : LocallyCompactSpace (C.parabolicRadical P) :=
  (C.isClosed_parabolicRadical P).locallyCompactSpace

instance secondCountableTopology_N : SecondCountableTopology C.N :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance secondCountableTopology_leviBorelRadical :
    SecondCountableTopology (C.leviBorelRadical P) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance secondCountableTopology_parabolicRadical :
    SecondCountableTopology (C.parabolicRadical P) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance locallyCompactSpace_standardLevi : LocallyCompactSpace (C.standardLevi P) :=
  (C.isClosed_standardLevi P).locallyCompactSpace

end Instances

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- The integral points of the Levi Borel radical. -/
def leviBorelRadicalLevel : CompactOpenLevel (C.leviBorelRadical P) :=
  levelOfClosedSubgroup C.K _ (C.isClosed_coe_leviBorelRadical P)

/-- The integral points of the parabolic radical. -/
def parabolicRadicalLevel : CompactOpenLevel (C.parabolicRadical P) :=
  levelOfClosedSubgroup C.K _ (C.isClosed_parabolicRadical P)

/-- The Haar measure on the Levi Borel radical giving its integral points volume one. -/
def leviBorelRadicalVolume : Measure (C.leviBorelRadical P) :=
  Measure.haarMeasure (levelPositiveCompacts (C.leviBorelRadicalLevel P))

/-- Conjugation by a diagonal similitude on the Levi Borel radical. -/
def leviBorelConj (t : C.T) : C.leviBorelRadical P ≃ₜ* C.leviBorelRadical P :=
  normalizerConj _ ⟨t.val, C.torus_mem_normalizer_leviBorelRadical P t⟩

/-- The modulus of a diagonal similitude on the Levi Borel radical. -/
def leviBorelModulusChar (t : C.T) : ℝ≥0 :=
  mulEquivHaarChar (C.leviBorelConj P t)

/-- Conjugation by a Levi element on the parabolic radical. -/
def parabolicConj (m : C.standardLevi P) : C.parabolicRadical P ≃ₜ* C.parabolicRadical P :=
  normalizerConj _ ⟨m.val, C.mem_normalizer_parabolicRadical P m.property⟩

theorem parabolicModulus_eq (m : C.standardLevi P) :
    C.parabolicModulus P m = mulEquivHaarChar (C.parabolicConj P m) := rfl

theorem parabolicRadicalHaar_eq :
    C.parabolicRadicalHaar P =
      Measure.haarMeasure (levelPositiveCompacts (C.parabolicRadicalLevel P)) := rfl

theorem radicalHaar_eq : C.radicalHaar = Measure.haarMeasure (levelPositiveCompacts C.radicalLevel) :=
  rfl

theorem leviSatakeTransform_eq (f : HarmonicAnalysis.SchwartzBruhat (C.standardLevi P))
    (χ : C.T →* ℂˣ) :
    C.leviSatakeTransform P f χ =
      ∫ t : C.T, (∫ u : C.leviBorelRadical P,
        f ⟨t.val * u.val, (C.standardLevi P).mul_mem
          (C.torus_le_standardLevi P t.property) u.property.2⟩ ∂C.leviBorelRadicalVolume P) *
        (χ t : ℂ) * (Real.sqrt (C.leviBorelModulusChar P t) : ℝ) ∂C.torusHaar := rfl

instance isHaarMeasure_radicalHaar : C.radicalHaar.IsHaarMeasure := by
  rw [radicalHaar_eq]
  infer_instance

instance regular_radicalHaar : C.radicalHaar.Regular := by
  rw [radicalHaar_eq]
  infer_instance

instance isHaarMeasure_parabolicRadicalHaar : (C.parabolicRadicalHaar P).IsHaarMeasure := by
  rw [parabolicRadicalHaar_eq]
  infer_instance

instance regular_parabolicRadicalHaar : (C.parabolicRadicalHaar P).Regular := by
  rw [parabolicRadicalHaar_eq]
  infer_instance

instance sigmaFinite_parabolicRadicalHaar : SigmaFinite (C.parabolicRadicalHaar P) := by
  rw [parabolicRadicalHaar_eq]
  infer_instance

instance isHaarMeasure_leviBorelRadicalVolume : (C.leviBorelRadicalVolume P).IsHaarMeasure := by
  unfold leviBorelRadicalVolume
  infer_instance

instance regular_leviBorelRadicalVolume : (C.leviBorelRadicalVolume P).Regular := by
  unfold leviBorelRadicalVolume
  infer_instance

instance sigmaFinite_leviBorelRadicalVolume : SigmaFinite (C.leviBorelRadicalVolume P) := by
  unfold leviBorelRadicalVolume
  infer_instance

/-- Multiplication carries integral points of the two radicals onto the integral points of
the upper unitriangular radical. -/
theorem radicalEquiv_preimage_level :
    C.radicalEquiv P ⁻¹' (C.radicalLevel.subgroup : Set C.N) =
      ((C.leviBorelRadicalLevel P).subgroup : Set (C.leviBorelRadical P)) ×ˢ
        ((C.parabolicRadicalLevel P).subgroup : Set (C.parabolicRadical P)) := by
  ext ⟨a, b⟩
  change a.val * b.val ∈ C.K.subgroup ↔ a.val ∈ C.K.subgroup ∧ b.val ∈ C.K.subgroup
  constructor
  · intro h
    have hl := C.parabolicLevi_mul_radical P (C.leviBorelRadical_le_standardLevi P a.property)
      b.property
    have ha : a.val ∈ C.K.subgroup := by
      have hK := C.parabolicLevi_mem_K P ⟨a.val * b.val, (C.standardParabolic P).mul_mem
        (C.standardLevi_le_standardParabolic P (C.leviBorelRadical_le_standardLevi P a.property))
        (C.parabolicRadical_le_standardParabolic P b.property)⟩ h
      rw [hl] at hK
      exact hK
    refine ⟨ha, ?_⟩
    have hb := C.K.subgroup.mul_mem (C.K.subgroup.inv_mem ha) h
    rwa [inv_mul_cancel_left] at hb
  · rintro ⟨ha, hb⟩
    exact C.K.subgroup.mul_mem ha hb

/-- The left-invariance of the product measure transported by the radical splitting. -/
theorem isMulLeftInvariant_map_radicalEquiv :
    Measure.IsMulLeftInvariant
      (((C.leviBorelRadicalVolume P).prod (C.parabolicRadicalHaar P)).map (C.radicalEquiv P)) := by
  constructor
  intro x
  have he : Measurable (C.radicalEquiv P) := (C.radicalEquiv P).continuous.measurable
  obtain ⟨⟨a₀, b₀⟩, rfl⟩ := (C.radicalEquiv P).surjective x
  let c : C.leviBorelRadical P → C.parabolicRadical P → C.parabolicRadical P :=
    fun a b => ⟨a.val⁻¹ * b₀.val * a.val, by
      simpa only [inv_inv] using C.conj_mem_parabolicRadical P
        (inv_mem (C.leviBorelRadical_le_standardLevi P a.property)) b₀.property⟩ * b
  have hc : Continuous (Function.uncurry c) := by
    refine Continuous.mul ?_ continuous_snd
    exact (((continuous_subtype_val.comp continuous_fst).inv.mul continuous_const).mul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have hΦ : MeasurePreserving (fun p : C.leviBorelRadical P × C.parabolicRadical P =>
      (a₀ * p.1, c p.1 p.2))
      ((C.leviBorelRadicalVolume P).prod (C.parabolicRadicalHaar P))
      ((C.leviBorelRadicalVolume P).prod (C.parabolicRadicalHaar P)) :=
    MeasurePreserving.skew_product (measurePreserving_mul_left _ a₀) hc.measurable
      (Filter.Eventually.of_forall fun a => map_mul_left_eq_self _ _)
  have hcomm : (fun y => C.radicalEquiv P (a₀, b₀) * y) ∘ C.radicalEquiv P =
      C.radicalEquiv P ∘ fun p => (a₀ * p.1, c p.1 p.2) := by
    funext p
    apply Subtype.ext
    change a₀.val * b₀.val * (p.1.val * p.2.val) =
      a₀.val * p.1.val * (p.1.val⁻¹ * b₀.val * p.1.val * p.2.val)
    group
  rw [Measure.map_map (measurable_const_mul _) he, hcomm, ← Measure.map_map he hΦ.measurable,
    hΦ.map_eq]

/-- The Haar measure of the upper unitriangular radical is the product of the Haar
measures of the Levi Borel radical and of the parabolic radical. -/
theorem map_radicalEquiv_prod :
    ((C.leviBorelRadicalVolume P).prod (C.parabolicRadicalHaar P)).map (C.radicalEquiv P) =
      C.radicalHaar := by
  have he : Measurable (C.radicalEquiv P) := (C.radicalEquiv P).continuous.measurable
  have : SigmaFinite
      (((C.leviBorelRadicalVolume P).prod (C.parabolicRadicalHaar P)).map (C.radicalEquiv P)) :=
    (C.radicalEquiv P).toMeasurableEquiv.sigmaFinite_map
  have := C.isMulLeftInvariant_map_radicalEquiv P
  have hK : ((C.leviBorelRadicalVolume P).prod (C.parabolicRadicalHaar P)).map (C.radicalEquiv P)
      (levelPositiveCompacts C.radicalLevel) = 1 := by
    change ((C.leviBorelRadicalVolume P).prod (C.parabolicRadicalHaar P)).map (C.radicalEquiv P)
      (C.radicalLevel.subgroup : Set C.N) = 1
    have hm : MeasurableSet (C.radicalLevel.subgroup : Set C.N) :=
      C.radicalLevel.openSubgroup.isOpen.measurableSet
    rw [Measure.map_apply he hm]
    rw [C.radicalEquiv_preimage_level P, Measure.prod_prod, C.parabolicRadicalHaar_eq]
    change Measure.haarMeasure (levelPositiveCompacts (C.leviBorelRadicalLevel P))
        (levelPositiveCompacts (C.leviBorelRadicalLevel P)) *
      Measure.haarMeasure (levelPositiveCompacts (C.parabolicRadicalLevel P))
        (levelPositiveCompacts (C.parabolicRadicalLevel P)) = 1
    rw [Measure.haarMeasure_self, Measure.haarMeasure_self, one_mul]
  rw [Measure.haarMeasure_unique (((C.leviBorelRadicalVolume P).prod
    (C.parabolicRadicalHaar P)).map (C.radicalEquiv P)) (levelPositiveCompacts C.radicalLevel),
    hK, one_smul, C.radicalHaar_eq]

private theorem nnreal_eq_mul_of_smul {a b c : ℝ≥0} {x y : ℝ≥0∞} (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : b • x = 1) (hy : c • y = 1) (h : a • (x * y) = 1) : a = b * c := by
  rw [ENNReal.smul_def, smul_eq_mul] at hx hy h
  have hx' : x = ((b⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv hb]
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hx)
  have hy' : y = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv hc]
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hy)
  rw [hx', hy', ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_eq_one] at h
  field_simp at h
  rw [h]

/-- The modulus of a diagonal similitude on the upper unitriangular radical is the
product of its moduli on the Levi Borel radical and on the parabolic radical. -/
theorem borelModulus_eq_mul (t : C.T) :
    C.borelModulus t = C.leviBorelModulusChar P t *
      C.parabolicModulus P ⟨t.val, C.torus_le_standardLevi P t.property⟩ := by
  let tM : C.standardLevi P := ⟨t.val, C.torus_le_standardLevi P t.property⟩
  have hN := mulEquivHaarChar_smul_preimage C.radicalHaar (X := (C.radicalLevel.subgroup : Set C.N))
    (C.torusConj t)
  have hM := mulEquivHaarChar_smul_preimage (C.leviBorelRadicalVolume P)
    (X := ((C.leviBorelRadicalLevel P).subgroup : Set (C.leviBorelRadical P))) (C.leviBorelConj P t)
  have hP := mulEquivHaarChar_smul_preimage (C.parabolicRadicalHaar P)
    (X := ((C.parabolicRadicalLevel P).subgroup : Set (C.parabolicRadical P))) (C.parabolicConj P tM)
  have hone : C.radicalHaar (C.radicalLevel.subgroup : Set C.N) = 1 := C.radicalHaar_level
  have hMone : C.leviBorelRadicalVolume P
      ((C.leviBorelRadicalLevel P).subgroup : Set (C.leviBorelRadical P)) = 1 :=
    Measure.haarMeasure_self
  have hPone : C.parabolicRadicalHaar P
      ((C.parabolicRadicalLevel P).subgroup : Set (C.parabolicRadical P)) = 1 :=
    Measure.haarMeasure_self
  rw [hone] at hN
  rw [hMone] at hM
  rw [hPone] at hP
  have hpre : C.radicalEquiv P ⁻¹' (C.torusConj t ⁻¹' (C.radicalLevel.subgroup : Set C.N)) =
      (C.leviBorelConj P t ⁻¹' ((C.leviBorelRadicalLevel P).subgroup : Set (C.leviBorelRadical P))) ×ˢ
        (C.parabolicConj P tM ⁻¹'
          ((C.parabolicRadicalLevel P).subgroup : Set (C.parabolicRadical P))) := by
    have hcomm (p : C.leviBorelRadical P × C.parabolicRadical P) :
        C.torusConj t (C.radicalEquiv P p) =
          C.radicalEquiv P (C.leviBorelConj P t p.1, C.parabolicConj P tM p.2) := by
      apply Subtype.ext
      change t.val * (p.1.val * p.2.val) * t.val⁻¹ =
        (t.val * p.1.val * t.val⁻¹) * (t.val * p.2.val * t.val⁻¹)
      group
    ext p
    change C.torusConj t (C.radicalEquiv P p) ∈ (C.radicalLevel.subgroup : Set C.N) ↔ _
    rw [hcomm, ← Set.mem_preimage, C.radicalEquiv_preimage_level P]
    rfl
  have hmeas : MeasurableSet (C.torusConj t ⁻¹' (C.radicalLevel.subgroup : Set C.N)) :=
    (C.radicalLevel.openSubgroup.isOpen.preimage (C.torusConj t).continuous).measurableSet
  rw [← C.map_radicalEquiv_prod P, Measure.map_apply (C.radicalEquiv P).continuous.measurable hmeas,
    hpre, Measure.prod_prod] at hN
  change mulEquivHaarChar (C.torusConj t) =
    mulEquivHaarChar (C.leviBorelConj P t) * mulEquivHaarChar (C.parabolicConj P tM)
  exact nnreal_eq_mul_of_smul (mulEquivHaarChar_pos _).ne' (mulEquivHaarChar_pos _).ne' hM hP hN

end SimilitudeModel

end Langlands.BaseChange.Unitary
