import Langlands.Covering.KazhdanPatterson.KPTraceSplitIntegral
import Langlands.Covering.KazhdanPatterson.KPTraceCentreProduct

/-! # Central averaging before or after passage to a split quotient -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.Topology

variable {G P M : Type*}
  [Group G] [TopologicalSpace G] [CommGroup P] [TopologicalSpace P]
  [Group M] [TopologicalSpace M] (e : G ≃ₜ* P × M)

local notation "ZG" => Subgroup.center G
local notation "ZM" => Subgroup.center M

/-- The quotient coordinate of a central element. -/
def kpTraceCentreSnd : ZG →* ZM :=
  ((MonoidHom.snd P M).comp (e.toMonoidHom.comp (ZG).subtype)).codRestrict ZM fun z => by
    have hz : e z.val ∈ Subgroup.center (P × M) :=
      Subgroup.map_center_le_center e.surjective ⟨_,z.property,rfl⟩
    rw [Subgroup.center_prod] at hz
    exact hz.2

/-- The split factor lies in the centre, so only the second coordinate is restricted. -/
def kpTraceSplitCentreEquiv : P × ZM ≃ₜ* ZG where
  toFun x := ⟨e.symm (x.1,x.2.val), Subgroup.map_center_le_center e.symm.surjective
    ⟨_, by rw [Subgroup.center_prod, CommGroup.center_eq_top]; exact ⟨Subgroup.mem_top _,x.2.property⟩, rfl⟩⟩
  invFun z := ((e z.val).1,kpTraceCentreSnd e z)
  left_inv x := by
    apply Prod.ext
    · exact congrArg (Prod.fst (β := M)) (e.apply_symm_apply (x.1,x.2.val))
    · exact Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (x.1,x.2.val)))
  right_inv z := Subtype.ext (e.symm_apply_apply _)
  map_mul' x y := Subtype.ext (map_mul e.symm (x.1,x.2.val) (y.1,y.2.val))
  continuous_toFun := (e.symm.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_invFun := (e.continuous.comp continuous_subtype_val).fst.prodMk
    ((e.continuous.comp continuous_subtype_val).snd.subtype_mk _)

variable [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [IsTopologicalGroup P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [IsTopologicalGroup M] [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [MeasurableSpace P] [BorelSpace P] [MeasurableSpace (Subgroup.center M)]
  [BorelSpace (Subgroup.center M)] [MeasurableSpace (Subgroup.center G)]
  [BorelSpace (Subgroup.center G)]
  (α : Measure P) [α.IsHaarMeasure] (ν : Measure (Subgroup.center M)) [ν.IsHaarMeasure]

/-- Use the split parameter and quotient centre measures to normalize Haar on the centre. -/
def kpTraceSplitCentreMeasure : Measure ZG := (α.prod ν).map (kpTraceSplitCentreEquiv e)

private theorem closed_centre {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] : IsClosed (Subgroup.center H : Set H) := by
  rw [Subgroup.coe_center, ← Set.centralizer_univ]
  exact Set.isClosed_centralizer _

omit [T2Space G] [SecondCountableTopology P] [LocallyCompactSpace P] in
theorem kpTraceSplitCentreMeasure_haar : (kpTraceSplitCentreMeasure e α ν).IsHaarMeasure := by
  let := (closed_centre (H := M)).locallyCompactSpace
  let : SecondCountableTopology ZM := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology ZG := TopologicalSpace.Subtype.secondCountableTopology _
  exact (kpTraceSplitCentreEquiv e).isHaarMeasure_map (α.prod ν)

/-- The full central average of a split average equals the full central average upstairs,
with the character pulled back and the product normalization on the centre. -/
theorem kpTraceSplitAverage_centerAverage [α.IsMulRightInvariant]
    (ω : ZM →* ℂˣ) (hω : Continuous ω) {k : G → ℂ} (hk : Continuous k)
    (hK : HasCompactSupport k) (g : G) :
    centerAverage ν ω (kpTraceSplitAverage e α k) (e g).2 =
      centerAverage (kpTraceSplitCentreMeasure e α ν) (ω.comp (kpTraceCentreSnd e)) k g := by
  let := (closed_centre (H := M)).locallyCompactSpace
  let : SecondCountableTopology ZM := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology ZG := TopologicalSpace.Subtype.secondCountableTopology _
  let d := kpTraceSplitCentreEquiv e
  let a (z : ZG) := k (z.val * g) * (ω (kpTraceCentreSnd e z) : ℂ)
  have he : (∫ z, a z ∂kpTraceSplitCentreMeasure e α ν) = ∫ x, a (d x) ∂α.prod ν :=
    integral_map_equiv d.toHomeomorph.toMeasurableEquiv a
  have hd : IsClosedEmbedding (fun z : ZG => z.val * g) :=
    (Homeomorph.mulRight g).isClosedEmbedding.comp closed_centre.isClosedEmbedding_subtypeVal
  have hc : Continuous (kpTraceCentreSnd e) :=
    (e.continuous.comp continuous_subtype_val).snd.subtype_mk _
  have ha : Continuous a := (hk.comp hd.continuous).mul (Units.continuous_val.comp (hω.comp hc))
  have hs : HasCompactSupport a := (hK.comp_isClosedEmbedding hd).mul_right
  have hi : Integrable (fun x => a (d x)) (α.prod ν) := (ha.comp d.continuous).integrable_of_hasCompactSupport
    (μ := α.prod ν) (hs.comp_homeomorph d.toHomeomorph)
  refine Eq.trans ?_ he.symm
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro z
  change (∫ p, k (e.symm (p,z.val * (e g).2)) ∂α) * (ω z : ℂ) = _
  rw [← integral_mul_const, ← integral_mul_right_eq_self (μ := α)
    (fun p => k (e.symm (p,z.val * (e g).2)) * (ω z : ℂ)) (e g).1]
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro p
  have hd' : e (d (p,z)).val = (p,z.val) := e.apply_symm_apply _
  have hz : kpTraceCentreSnd e (d (p,z)) = z := Subtype.ext (congrArg Prod.snd hd')
  unfold a
  rw [hz]
  congr 2
  apply e.injective
  rw [map_mul, hd', e.apply_symm_apply]
  rfl

open scoped Classical

/-- Factor a central average on the quotient using local central coordinates upstairs.
The reference integrand `B` fixes the proportionality constant for the entire family. -/
theorem kpTraceSplitAverage_central_product [α.IsMulRightInvariant] [LocallyCompactSpace G]
    (ω : ZM →* ℂˣ) (hω : Continuous ω) {k : G → ℂ} (hk : Continuous k)
    (hK : HasCompactSupport k) (g : G) {B : ZG → ℂ} (hB : Continuous B) (hBK : HasCompactSupport B)
    {V : Type*} {A : V → Type*} [∀ i, CommGroup (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, T2Space (A i)] [∀ i, SecondCountableTopology (A i)] [∀ i, IsTopologicalGroup (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
    (m : ∀ i, Measure (A i)) [∀ i, (m i).IsHaarMeasure] [∀ i, SigmaFinite (m i)]
    [∀ i, (m i).IsInvInvariant] (S : Finset V) {j : (∀ i : S, A i) → ZG} (hj : Continuous j)
    (χ : ∀ i, A i →* ℂˣ) (hχ : ∀ i, Continuous (χ i))
    {φ b : ∀ i, A i → ℂ} (hφ : ∀ i, Continuous (φ i)) (hφK : ∀ i, HasCompactSupport (φ i))
    (hb : ∀ i, Continuous (b i)) (hbK : ∀ i, HasCompactSupport (b i))
    (h1 : ∀ i, ∫ x, b i x ∂m i = 1) (ht : ∀ i ∉ S, ∀ x, φ i x * (χ i x : ℂ) = b i x)
    (h : ∀ z : ZG, ∃ y : ∀ i, A i, (fun i => b i (y i)).HasFiniteMulSupport ∧
      ∀ t : ∀ i : S, A i, let x := fun i => if hi : i ∈ S then y i / t ⟨i,hi⟩ else y i
        let w := (j t)⁻¹ * z
        (fun i => φ i (x i)).HasFiniteMulSupport ∧
        (fun i => (χ i (x i) : ℂ)).HasFiniteMulSupport ∧
        k (w.val * g) = ∏ᶠ i, φ i (x i) ∧
        (ω (kpTraceCentreSnd e w) : ℂ) = ∏ᶠ i, (χ i (x i) : ℂ) ∧
        B w = ∏ᶠ i, b i (x i)) :
    centerAverage ν ω (kpTraceSplitAverage e α k) (e g).2 =
      (∏ᶠ i, ∫ x, φ i x * (χ i x : ℂ) ∂m i) * ∫ z, B z ∂kpTraceSplitCentreMeasure e α ν := by
  let := (closed_centre (H := G)).locallyCompactSpace
  let : SecondCountableTopology ZG := TopologicalSpace.Subtype.secondCountableTopology _
  let := kpTraceSplitCentreMeasure_haar e α ν
  rw [kpTraceSplitAverage_centerAverage e α ν ω hω hk hK]
  have hd : IsClosedEmbedding (fun z : ZG => z.val * g) :=
    (Homeomorph.mulRight g).isClosedEmbedding.comp closed_centre.isClosedEmbedding_subtypeVal
  have hc : Continuous (kpTraceCentreSnd e) :=
    (e.continuous.comp continuous_subtype_val).snd.subtype_mk _
  refine kpTraceCentreFactors.integral_finprod (kpTraceSplitCentreMeasure e α ν) m S hj
    ((hk.comp hd.continuous).mul (Units.continuous_val.comp (hω.comp hc)))
    (hK.comp_isClosedEmbedding hd).mul_right hB hBK
    (f := fun i x => φ i x * (χ i x : ℂ))
    (fun i => (hφ i).mul (Units.continuous_val.comp (hχ i))) (fun i => (hφK i).mul_right)
    hb hbK h1 (fun i hi => funext (ht i hi)) ?_
  intro z
  obtain ⟨y,hy,hy'⟩ := h z
  refine ⟨y,hy,fun t => ?_⟩
  obtain ⟨hf,hc',hf',hχ',hb'⟩ := hy' t
  exact ⟨(congrArg₂ (· * ·) hf' hχ').trans (finprod_mul_distrib hf hc').symm, hb'⟩

end Langlands.KazhdanPatterson
