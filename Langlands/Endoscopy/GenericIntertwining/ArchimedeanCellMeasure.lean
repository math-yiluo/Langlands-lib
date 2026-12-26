import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCellChart
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanModerateAction

/-! # The product normalization of Haar measure on a refined Jacquet cell -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean _root_.MeasureTheory

universe u v b

private theorem haar_product_chart {A C D : Type*} [Group A] [Group C] [Group D]
    [TopologicalSpace A] [TopologicalSpace C] [TopologicalSpace D]
    [IsTopologicalGroup A] [IsTopologicalGroup C] [IsTopologicalGroup D]
    [SecondCountableTopology A] [SecondCountableTopology C] [SecondCountableTopology D]
    [MeasurableSpace A] [MeasurableSpace C] [MeasurableSpace D]
    [BorelSpace A] [BorelSpace C] [BorelSpace D]
    (e : A × C ≃ₜ D) (hf : ∀ z w, (e.symm (z*w)).1 = (e.symm z).1 * (e.symm w).1)
    (j : C →* D) (hj : ∀ y n t, e (y, n*t) = e (y, n) * j t)
    (μ : Measure A) (ν : Measure C) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    [SFinite μ] [SFinite ν] : ((μ.prod ν).map e).IsHaarMeasure := by
  refine { toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map _ e
           toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective
           map_mul_left_eq_self := ?_ }
  intro z
  let k := fun y : A => (e.symm (z * e (y, 1))).2
  have hk : Continuous k := (e.symm.continuous.comp
    (continuous_const.mul (e.continuous.comp (continuous_id.prodMk continuous_const)))).snd
  let T := fun t : A × C => ((e.symm z).1 * t.1, k t.1 * t.2)
  have hT : MeasurePreserving T (μ.prod ν) (μ.prod ν) :=
    (measurePreserving_mul_left μ (e.symm z).1).skew_product (g := fun y n => k y * n)
      (((hk.comp continuous_fst).mul continuous_snd).measurable)
      (.of_forall fun y => (measurePreserving_mul_left ν (k y)).map_eq)
  have he : (z * ·) ∘ e = e ∘ T := by
    funext t
    have h : e.symm (z * e (t.1, 1)) = ((e.symm z).1 * t.1, k t.1) := by
      refine Prod.ext ?_ rfl
      rw [hf, e.symm_apply_apply]
    change z * e (t.1, t.2) = e ((e.symm z).1 * t.1, k t.1 * t.2)
    rw [hj, ← h, e.apply_symm_apply, mul_assoc, ← hj, one_mul]
  rw [Measure.map_map (measurable_const_mul z) e.measurable, he,
    ← Measure.map_map e.measurable hT.measurable, hT.map_eq]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {Q : ParabolicPair P.zeroLevi} [MeasurableSpace G] [BorelSpace G]
  {U : Subgroup G} {V : Subgroup P.zeroLeviSubgroup}
  {a : JacquetCell V} {c d : JacquetCell U} {ψ : V →* ℂˣ} {χ : U →* ℂˣ}

omit [BorelSpace G] in
theorem sFinite_of_opposite (ho : c.opp = P.coverNbar (MonoidHom.id G)) : SFinite c.μ := by
  have := R.locallyCompactSpace
  have := R.secondCountableTopology
  have hd : IsClosed (c.domain : Set G) := by
    have he : (c.domain : Set G) = (fun n => c.long⁻¹ * n * c.long) ⁻¹'
        (P.oppositePair.nilradicalSubgroup : Set G) := by
      ext n
      exact (c.mem_domain n).trans (by rw [ho, P.coverNbar_id]; rfl)
    rw [he]
    exact P.oppositePair.isClosed_nilradicalSubgroup.preimage
      ((continuous_const.mul continuous_id).mul continuous_const)
  have : LocallyCompactSpace c.domain := hd.locallyCompactSpace
  have : SecondCountableTopology c.domain :=
    inferInstanceAs (SecondCountableTopology ↥(c.domain : Set G))
  have := c.haar
  infer_instance

namespace CellProduct

variable (p : CellProduct a c d ψ χ) (h : Opposites Q a c d)

include h in
theorem haar_chart : ((a.μ.prod c.μ).map p.chart).IsHaarMeasure := by
  have := R.secondCountableTopology
  have := P.zeroLevi.secondCountableTopology
  have : SecondCountableTopology a.domain :=
    inferInstanceAs (SecondCountableTopology ↥(a.domain : Set P.zeroLeviSubgroup))
  have : SecondCountableTopology c.domain :=
    inferInstanceAs (SecondCountableTopology ↥(c.domain : Set G))
  have : SecondCountableTopology d.domain :=
    inferInstanceAs (SecondCountableTopology ↥(d.domain : Set G))
  have := a.haar
  have := c.haar
  have := sFinite_of_opposite h.inner
  have := sFinite_of_opposite h.outer
  refine haar_product_chart (p.homeomorph h) (p.fst_mul h) (Subgroup.inclusion p.outer)
    (fun y n t => ?_) a.μ c.μ
  change p.chart (y, n*t) = p.chart (y,n) * Subgroup.inclusion p.outer t
  rw [chart, chart, map_mul]
  exact (mul_assoc _ _ _).symm

/-- Keep all geometric data of the full cell and give it the transported product measure. -/
def normalizedCell : JacquetCell U :=
  { d with μ := (a.μ.prod c.μ).map p.chart, haar := p.haar_chart h }

theorem normalized : CellProduct a c (p.normalizedCell h) ψ χ :=
  ⟨p.long, p.inner, p.outer, p.character⟩

theorem measurePreserving : MeasurePreserving (p.normalized h).chart (a.μ.prod c.μ)
    (p.normalizedCell h).μ := by
  have := R.secondCountableTopology
  have := P.zeroLevi.secondCountableTopology
  have : SecondCountableTopology a.domain :=
    inferInstanceAs (SecondCountableTopology ↥(a.domain : Set P.zeroLeviSubgroup))
  exact ⟨p.continuous_chart.measurable, rfl⟩

variable {B : ParabolicPair R} {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup}
  {ω : Module.Dual ℂ σ.Space} {L : ∀ t, Whittaker.functionals V ψ (Ind Q σ t)}
  {Ω : ∀ t, Whittaker.functionals U χ (Ind (P.refinement Q) (P.refinementCoefficient Q σ) t)}

theorem smooth_normalized (ht : SmoothWhittaker d χ (P.refinementCoefficient Q σ) ω) :
    SmoothWhittaker (p.normalizedCell h) χ (P.refinementCoefficient Q σ) ω :=
  ⟨ht.continuous, ht.nonzero, ht.equivariant⟩

theorem generic_normalized (hd : GenericCell B (P.refinement Q) d χ) :
    GenericCell B (P.refinement Q) (p.normalizedCell h) χ :=
  ⟨hd.minimal, hd.standard, hd.opposite, hd.compact, hd.radical, hd.continuous, hd.unitary, hd.generic⟩

theorem jacquetStages_normalized (hc : GenericCell B P c χ)
    (hu : σ.IsUnitary) (hs : SmoothWhittaker a ψ σ ω)
    (ht : SmoothWhittaker d χ (P.refinementCoefficient Q σ) ω)
    (hL : EntireJacquet a ψ σ ω L)
    (hΩ : EntireJacquet (p.normalizedCell h) χ (P.refinementCoefficient Q σ) ω Ω)
    (x : Q.ComplexDual) : Nonempty (JacquetStages c χ σ x (L x).val Ω) := by
  have := sFinite_of_opposite h.inner
  exact (p.normalized h).jacquetStages_of_generic (p.measurePreserving h) hc hu hs
    (p.smooth_normalized h ht) hL hΩ x

end CellProduct

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
