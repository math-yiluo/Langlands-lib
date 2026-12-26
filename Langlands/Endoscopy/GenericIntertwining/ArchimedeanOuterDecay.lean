import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLevelTopology
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSameLevi
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanQuotientJacobian
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSimultaneous
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement

/-! # The outer Jacquet weight on the opposite radical -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Set

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {B P : ParabolicPair R}

/-- A fixed translation of the parameter can be absorbed by increasing the depth. -/
theorem exists_cone_sub (ξ : P.ComplexDual) (r : ℝ) :
    ∃ b : ℝ, ∀ y ∈ P.positiveConeTranslate b, y - ξ ∈ P.positiveConeTranslate r := by
  let l := Complex.reLm.comp (show P.splitPart →ₗ[ℝ] ℂ from ξ)
  obtain ⟨D, hD⟩ := P.exists_isTraceDual_of_linearForm l
  obtain ⟨s, hs⟩ := (P.positiveRoots_finite.image (fun α => α D)).bddAbove
  refine ⟨r + s, fun y hy α hα H hH => ?_⟩
  have h : (ξ H).re ≤ s := by
    change l H ≤ s
    rw [← hD H, traceForm_comm, hH D]
    exact hs (mem_image_of_mem _ hα)
  change r < (y H - ξ H).re
  rw [Complex.sub_re]
  exact lt_sub_iff_add_lt.mpr ((add_le_add_right h r).trans_lt (hy α hα H hH))

variable [MeasurableSpace G] {U : Subgroup G} {χ : U →* ℂˣ} {c : JacquetCell U}
  {w : WeylLift P P.oppositePair}

namespace OuterDecay

omit [MeasurableSpace G] in
private theorem radical_eq : radical P.oppositePair = P.coverNbar (MonoidHom.id G) := by
  rw [radical, P.oppositePair.coverN_id, P.coverNbar_id]

/-- Conjugation into the group of opposite representatives for the identity lift. -/
def cellEquiv (ho : c.opp = P.coverNbar (MonoidHom.id G)) (hw : w.rep = 1) :
    c.domain ≃ₜ* w.complement where
  toFun n := ⟨⟨c.long⁻¹ * (n : G) * c.long, by
    rw [radical_eq, ← ho, ← c.mem_domain]
    exact n.property⟩, by
    rw [w.mem_complement, hw, inv_one, one_mul, mul_one]
    change c.long⁻¹ * (n : G) * c.long ∈ P.coverNbar (MonoidHom.id G)
    rw [← ho]
    exact (c.mem_domain _).mp n.property⟩
  invFun m := ⟨c.long * m.val.val * c.long⁻¹, by
    rw [c.mem_domain, ho, ← radical_eq]
    convert m.val.property using 1
    group⟩
  left_inv n := by
    apply Subtype.ext
    change c.long * (c.long⁻¹ * (n : G) * c.long) * c.long⁻¹ = (n : G)
    group
  right_inv m := by
    apply Subtype.ext
    apply Subtype.ext
    change c.long⁻¹ * (c.long * m.val.val * c.long⁻¹) * c.long = m.val.val
    group
  map_mul' n m := by
    apply Subtype.ext
    apply Subtype.ext
    change c.long⁻¹ * ((n : G) * (m : G)) * c.long =
      c.long⁻¹ * (n : G) * c.long * (c.long⁻¹ * (m : G) * c.long)
    group
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
      continuous_const

theorem height_cellEquiv (ho : c.opp = P.coverNbar (MonoidHom.id G)) (hw : w.rep = 1)
    (hk : c.long ∈ R.maximalCompact) (n : c.domain) :
    w.height (w.complementHomeomorph w.hasOppositeRepresentatives (cellEquiv ho hw n)) =
      P.iwasawaHeight (n.val⁻¹ * c.long) := by
  rw [w.complementHomeomorph_apply, w.height_mk, hw, mul_one]
  change P.iwasawaHeight ((c.long⁻¹ * (n : G) * c.long)⁻¹) = _
  rw [mul_inv_rev, mul_inv_rev, inv_inv]
  exact P.iwasawaHeight_compact_mul (⟨c.long, hk⟩ : R.maximalCompact)⁻¹ _

set_option maxHeartbeats 600000 in
theorem of_opposite [BorelSpace G] (ho : c.opp = P.coverNbar (MonoidHom.id G))
    (hk : c.long ∈ R.maximalCompact) : OuterDecay P c := by
  let w : WeylLift P P.oppositePair := WeylLift.sameLevi rfl
  have hw : w.rep = 1 := rfl
  let e := cellEquiv ho hw
  let : MeasurableSpace w.domain := borel _
  have : BorelSpace w.domain := ⟨rfl⟩
  have := c.haar
  let μ := c.μ.map e
  have : μ.IsHaarMeasure := e.isHaarMeasure_map _
  have := w.finite_quotientHaar w.hasOppositeRepresentatives μ
  have hm := w.measureLaw_quotientHaar w.hasOppositeRepresentatives μ
  obtain ⟨r, hr⟩ := w.exists_integrable_inversionCone hm w.hasOppositeRepresentatives
  intro η
  let ξ := η + ParabolicPair.ComplexDual.ofReal (P := P) P.rho
  obtain ⟨b, hb⟩ := exists_cone_sub ξ r
  refine ⟨b, fun y hy => ?_⟩
  have h := interior_subset (hr (w.mem_inversionCone le_rfl (hb y hy)))
  change Integrable (w.weight (y - ξ)) (w.quotientHaar w.hasOppositeRepresentatives μ) at h
  have h' := (h.comp_measurable (w.complementHomeomorph w.hasOppositeRepresentatives).measurable).comp_measurable
    e.continuous.measurable
  refine h'.congr (.of_forall fun n => ?_)
  simp only [Function.comp_apply, WeylLift.weight, e, height_cellEquiv ho hw hk]
  congr 1
  let H := P.iwasawaHeight (n.val⁻¹ * c.long)
  change -(y H - (η H + (P.rho H : ℂ))).re - P.rho H = (η H - y H).re
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
  ring

end OuterDecay

theorem GenericCell.outerDecay [BorelSpace G] (h : GenericCell B P c χ) : OuterDecay P c :=
  .of_opposite h.opposite h.compact

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
