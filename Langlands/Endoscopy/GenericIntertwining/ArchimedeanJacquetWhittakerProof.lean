import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetWhittakerStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvaluation
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicCoinvariantsInStages
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRayConjugation
import Langlands.Representation.RealReductive.ParabolicRefinementNilradical
import Langlands.Representation.RealReductive.NilradicalConjugationHaar
import Langlands.Representation.RealReductive.ParabolicNilradicalLangHaar

/-! # Equivariance of the Jacquet integral for smooth inducing forms -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory
open scoped Pointwise

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {B P : ParabolicPair R}

private theorem factor_radical (hB : B.IsMinimal) (h : B.StandardFace P)
    {g : G} (hg : g ∈ B.nilradicalSubgroup) :
    ∃ (m : P.zeroLeviSubgroup) (d : P.nilradicalSubgroup), g = m.val * d.val := by
  let Q := B.zeroLeviMinimalPair P hB h.splitPart_le
  have he : (P.refinement Q).nilradical = B.nilradical := by
    rw [P.refinement_nilradical, sup_comm]
    exact h.nilradical_sup_zeroLevi hB
  have he' : (P.refinement Q).nilradicalSubgroup = B.nilradicalSubgroup := by
    unfold ParabolicPair.nilradicalSubgroup
    rw [he]
  rw [← he'] at hg
  change g ∈ ((P.refinement Q).nilradicalSubgroup : Set G) at hg
  rw [P.refinement_nilradicalSubgroup] at hg
  obtain ⟨_, ⟨m, _, rfl⟩, d, hd, rfl⟩ := hg
  exact ⟨m, ⟨d, hd⟩, rfl⟩

variable [MeasurableSpace G] {U : Subgroup G} {c : JacquetCell U} {χ : U →* ℂˣ}

private theorem radical_mem (c : JacquetCell U) (h : c.opp = P.nilradicalSubgroup)
    (n : c.domain) : c.long⁻¹ * n.val * c.long ∈ P.nilradicalSubgroup := by
  rw [← h]
  exact (c.mem_domain _).mp n.property

private theorem radical_symm_mem (c : JacquetCell U) (h : c.opp = P.nilradicalSubgroup)
    (d : P.nilradicalSubgroup) : c.long * d.val * c.long⁻¹ ∈ c.domain := by
  rw [c.mem_domain, h, show c.long⁻¹ * (c.long * d.val * c.long⁻¹) * c.long = d.val by group]
  exact d.property

/-- Conjugation identifies the measured cell group with the standard radical. -/
private def radicalEquiv (c : JacquetCell U) (h : c.opp = P.nilradicalSubgroup) :
    c.domain ≃ₜ* P.nilradicalSubgroup where
  toFun n := ⟨c.long⁻¹ * n.val * c.long, radical_mem c h n⟩
  invFun d := ⟨c.long * d.val * c.long⁻¹, radical_symm_mem c h d⟩
  left_inv n := Subtype.ext (by simp [mul_assoc])
  right_inv n := Subtype.ext (by simp [mul_assoc])
  map_mul' n n' := Subtype.ext (by simp [mul_assoc])
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

variable {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ω : Module.Dual ℂ σ.Space}
  {x : P.ComplexDual}

private theorem kernel_translate (hω : SmoothWhittaker c χ σ ω)
    (F : P.normalizedInductionSmooth σ x) (u a : U) (m : P.zeroLeviSubgroup)
    (ha : a.val = c.long * m.val * c.long⁻¹) (n t : c.domain)
    (he : Subgroup.inclusion c.le n * u = a * Subgroup.inclusion c.le t) :
    integrand c χ ω (Ind P σ x u F) n = (χ u : ℂ) * integrand c χ ω F t := by
  have hg : n.val * u.val = a.val * t.val := congrArg Subtype.val he
  have hx : u.val⁻¹ * (n.val⁻¹ * c.long) = (t.val⁻¹ * c.long) * m.val⁻¹ := by
    rw [← mul_assoc, ← mul_inv_rev, hg, ha]
    group
  have hf : F.val (t.val⁻¹ * c.long * m.val⁻¹) = σ.action m (F.val (t.val⁻¹ * c.long)) := by
    let m' : P.coverM (MonoidHom.id G) := ⟨m, m.property⟩
    have h := F.property.2 (t.val⁻¹ * c.long) m'⁻¹ 0 1
    rw [P.coverA_id_zero, Subgroup.coe_one, mul_one, mul_one, inv_inv, map_zero,
      map_zero, Complex.ofReal_zero, add_zero, neg_zero, Complex.exp_zero, one_smul] at h
    exact h
  have hc := congrArg χ he
  rw [map_mul, map_mul] at hc
  have hc' : (χ (Subgroup.inclusion c.le n) : ℂ) * (χ u : ℂ) =
      (χ a : ℂ) * (χ (Subgroup.inclusion c.le t) : ℂ) := congrArg Units.val hc
  change ω (F.val (u.val⁻¹ * (n.val⁻¹ * c.long))) * _ = _
  rw [hx, hf, hω.equivariant m a ha _ (smooth_eval F _), integrand]
  field_simp
  linear_combination -ω (F.val (t.val⁻¹ * c.long)) * hc'

private theorem translate_integral [BorelSpace G] (Q : ParabolicPair R)
    (μ : Measure Q.nilradicalSubgroup) [μ.IsHaarMeasure]
    (m : Q.zeroLeviSubgroup) (d : Q.nilradicalSubgroup) (f : Q.nilradicalSubgroup → ℂ) :
    (∫ n, f (Q.nilradicalConj ⟨m.val⁻¹, (m⁻¹).property.1⟩ n * d) ∂μ) = ∫ n, f n ∂μ := by
  have := R.secondCountableTopology
  have := Q.isMulRightInvariant_nilradical μ
  exact (Q.integral_nilradicalConj_of_mem_zeroLeviSubgroup μ _ (m⁻¹).property
    (fun n => f (n * d))).trans (integral_mul_right_eq_self f d)

/-- The character law follows by a change of variables on the opposite radical. -/
theorem jacquetIntegralWhittaker : JacquetIntegralWhittaker.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R B P U c χ σ ω x hc hω _ u F
  have := R.secondCountableTopology
  let Q := P.oppositePair
  have hu : c.long⁻¹ * u.val * c.long ∈ B.nilradicalSubgroup := by
    rw [← hc.radical, show c.long * (c.long⁻¹ * u.val * c.long) * c.long⁻¹ = u.val by group]
    exact u.property
  obtain ⟨m, d, hmd⟩ := factor_radical hc.minimal hc.standard.some hu
  have hu' : u.val = c.long * (m.val * d.val) * c.long⁻¹ := by
    rw [← hmd]
    group
  let e := radicalEquiv (P := Q) c (hc.opposite.trans P.coverNbar_id)
  let a := u * (Subgroup.inclusion c.le (e.symm d))⁻¹
  have ha : a.val = c.long * m.val * c.long⁻¹ := by
    change u.val * (c.long * d.val * c.long⁻¹)⁻¹ = _
    rw [hu']
    group
  let ν := c.μ.map e
  have := c.haar
  have : ν.IsHaarMeasure := e.isHaarMeasure_map c.μ
  have hmap (f : c.domain → ℂ) : (∫ n, f n ∂c.μ) = ∫ n, f (e.symm n) ∂ν := by
    have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    unfold ν
    rw [he.integral_map]
    simp
  rw [hmap, hmap (integrand c χ ω F), ← translate_integral Q ν m d
    (fun n => integrand c χ ω F (e.symm n)), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
  apply kernel_translate hω F u a m ha
  apply Subtype.ext
  change (c.long * n.val * c.long⁻¹) * u.val =
    a.val * (c.long * (m.val⁻¹ * n.val * (m.val⁻¹)⁻¹ * d.val) * c.long⁻¹)
  rw [ha, hu']
  group

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
