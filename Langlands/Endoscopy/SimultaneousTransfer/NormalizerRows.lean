import Langlands.Endoscopy.SimultaneousTransfer.TransitionEquivariance

/-! # Twisted normalizers on the whole regular locus of a Levi -/
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.SimultaneousTransfer.SourceLevi
open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)
  (n : L.rationalNormalizer)

local notation "A" => L.normalizerChart n
local notation "I" => L.normalizerIso n⁻¹
local notation "tw" => rationalTwist M.α

private theorem chart_point (x : rationalPoints M.G) : (I).map x = (A).point x := by
  rw [L.normalizerIso_map, inv_inv]
  rfl

private theorem chart_group (x : rationalPoints M.G) : (I).points x = (A).group x := by
  apply L.L.chart.inj
  change L.L.chart.i (rationalPoints.map (L.algebraic n⁻¹).choose.hom x) =
    L.L.chart.i (L.groupMap n x)
  rw [L.groupMap_spec, L.L.points, L.L.points]
  change (x ≫ (L.algebraic n⁻¹).choose.hom.hom.hom) ≫ (L.L.levi ≫ L.L.incl).hom.hom = _
  rw [Category.assoc, ← Grp.comp_hom_hom, (L.algebraic n⁻¹).choose_spec,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self,
    Subgroup.coe_inv, inv_inv]
  rfl

/-- Inverse conjugation in the Levi without ambient regularity. -/
def regularRow (q : Regular M.α) : Regular M.α :=
  ⟨(A).point q.val, by rw [← L.chart_point]; exact ((I).regular_iff q.val).mp q.property⟩

local notation "R" q:max => L.regularRow n q

theorem regularRow_disc (q : Regular M.α) :
    sqrtDiscriminant M.α (R q).val = sqrtDiscriminant M.α q.val := by
  change sqrtDiscriminant M.α ((A).point q.val) = _
  rw [← L.chart_point, ChartIso.discriminant]

theorem regularRow_neutral (q : Regular M.α) (x : rationalPoints M.G) :
    (A).group x ∈ neutralPoints (M.D.model (R q)).i ↔ x ∈ neutralPoints (M.D.model q).i := by
  have hi := (I).represents _ (M.D.model q).represents
  rw [L.chart_point] at hi
  rw [← neutralPoints_eq_of_isRepresentedBy hi (M.D.model (R q)).represents, ← L.chart_group]
  have eq (y : rationalPoints (identityComponent (M.D.model q).Z)) :
      rationalPoints.map (identityComponentι _ ≫ (M.D.model q).i ≫ (I).group.hom) y =
        (I).points (rationalPoints.map (identityComponentι _ ≫ (M.D.model q).i) y) := by
    change _ = rationalPoints.map (I).group.hom _
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (I).points.injective ((eq y).symm.trans hy)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, eq y⟩

def regularNeutral (q : Regular M.α) : (neutralPoints (M.D.model q).i) ≃ₜ* (neutralPoints (M.D.model (R q)).i) where
  toFun x := ⟨(A).group x.val, (L.regularRow_neutral n q _).mpr x.property⟩
  invFun y := ⟨(A).group.symm y.val, (L.regularRow_neutral n q _).mp (by
    rw [ContinuousMulEquiv.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext ((A).group.symm_apply_apply _)
  right_inv y := Subtype.ext ((A).group.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul (A).group _ _)
  continuous_toFun := ((A).group.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((A).group.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem regularRow_index (q : Regular M.α) : M.D.index (R q) = M.D.index q := by
  let f := (A).group.toMulEquiv.toMonoidHom
  have he (U V : Subgroup (rationalPoints M.G)) (h : ∀ x, (A).group x ∈ V ↔ x ∈ U) :
      U.map f = V := by
    ext x
    obtain ⟨y, rfl⟩ := (A).group.surjective x
    exact ⟨fun ⟨a, ha, e⟩ => (h y).mpr ((A).group.injective e ▸ ha),
      fun hy => ⟨y, (h y).mp hy, rfl⟩⟩
  have full : ((tw).centralizer q.val).map f = (tw).centralizer (R q).val := by
    apply he
    intro x
    change (tw).conj ((A).group x) ((A).point q.val) = (A).point q.val ↔ (tw).conj x q.val = q.val
    rw [← Normalizer.orbit, (A).point.injective.eq_iff]
  rw [Source.index, Source.index, componentIndex_eq_relIndex, componentIndex_eq_relIndex,
    ← full, ← he _ _ (L.regularRow_neutral n q)]
  exact Subgroup.relIndex_map_map_of_injective _ _ (A).group.injective

/-- Agreement on one positive compact in the neutral stabilizer. -/
def RegularVolume (q : Regular M.α) : Prop :=
  ChartIso.Volume (L.regularNeutral n q) (M.D.neutral q).dh (M.D.neutral (R q)).dh

theorem regularVolume_common (coh : X.D.Coherent) (q : L.L.regular) : L.RegularVolume n q.val := by
  have h := (A).neutral coh q
  have eq : ((A).row q).val = R q.val := Subtype.ext ((A).same q)
  rw [eq] at h
  obtain ⟨e, he, hp⟩ := h
  have ee : e = L.regularNeutral n q.val := by
    ext x : 1
    exact Subtype.ext (he x)
  rw [ee] at hp
  let : LocallyCompactSpace (neutralPoints (M.D.model (R q.val)).i) := (M.D.neutral (R q.val)).closed.locallyCompactSpace
  exact ChartIso.Volume.of_preserving hp


private theorem scale (q : Regular M.α) (ν : Measure (LeftQuotient (neutralPoints (M.D.model (R q)).i)))
    [(Measure.map (L.regularNeutral n q) (M.D.neutral q).dh).IsMulRightInvariant]
    (hc : IsCompatible _ M.D.dg (Measure.map (L.regularNeutral n q) (M.D.neutral q).dh) ν) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ (L.RegularVolume n q → c = 1) ∧ ν = c • (M.D.neutral (R q)).ν := by
  let e := L.regularNeutral n q
  let m := M.D.neutral q
  let b := M.D.neutral (R q)
  let J := neutralPoints (M.D.model (R q)).i
  let : LocallyCompactSpace J := b.closed.locallyCompactSpace
  let : SecondCountableTopology J := TopologicalSpace.Subtype.secondCountableTopology _
  have result (c : ℝ≥0) (he : b.dh = c • Measure.map e m.dh) : ν = c • b.ν := by
    have hs := IsCompatible.smul_eq_smul b.closed hc b.compat (a := 1) (b := c)
      (one_smul _ _).symm he
    rw [one_smul] at hs
    exact hs.symm
  by_cases h : L.RegularVolume n q
  · refine ⟨1, one_ne_zero, fun _ => rfl, result 1 ?_⟩
    rw [one_smul]
    exact (ChartIso.Volume.preserving h).map_eq.symm
  · obtain ⟨c, ne, he⟩ := exists_eq_smul_of_isMulRightInvariant (Measure.map e m.dh) b.dh
    exact ⟨c, ne, fun v => (h v).elim, result c he⟩

/-- The quotient measure contributes one positive scalar independent of the test. -/
theorem regularRow_orbital (q : Regular M.α) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ (L.RegularVolume n q → c = 1) ∧ ∀ f : SchwartzBruhat (rationalPoints M.G),
      M.tests.orbital q ((A).tests f) =
        ((X.D.ω n.val : ℂ) * (c : ℂ)) * M.tests.orbital (R q) f := by
  let H := neutralPoints (M.D.model q).i
  let J := neutralPoints (M.D.model (R q)).i
  have mem (x : rationalPoints M.G) : (A).group x ∈ J ↔ x ∈ H := L.regularRow_neutral n q x
  let Q : LeftQuotient H ≃ₜ LeftQuotient J :=
    Homeomorph.Quotient.congr (A).group.toHomeomorph (by
      intro x y
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change y * x⁻¹ ∈ H ↔ (A).group y * ((A).group x)⁻¹ ∈ J
      rw [← map_inv, ← map_mul, mem])
  let m := M.D.neutral q
  let b := M.D.neutral (R q)
  have comp := isCompatible_map_equiv (A).group H J (L.regularNeutral n q) (fun _ => rfl)
    Q (fun _ => rfl) M.D.dg m.dh m.ν m.compat
  rw [(A).haar.map_eq] at comp
  let := isMulRightInvariant_map (L.regularNeutral n q) (M.D.neutral q).dh
  obtain ⟨c, hc, hv, hQ⟩ := L.scale n q (Measure.map Q m.ν) comp
  refine ⟨c, hc, hv, fun f => ?_⟩
  have ker : J ≤ M.D.ω.ker ↔ H ≤ M.D.ω.ker := by
    constructor
    · intro hj x hx
      exact ((A).character x).symm.trans (hj ((mem x).mpr hx))
    · intro hh x hx
      obtain ⟨y, rfl⟩ := (A).group.surjective x
      exact ((A).character y).trans (hh ((mem y).mp hx))
  let v := weightedOrbit (rationalTwist M.α) (R q).val (M.D.le (R q)) M.D.ω f
  let u := weightedOrbit (rationalTwist M.α) q.val (M.D.le q) M.D.ω ((A).tests f)
  have pointwise (z : LeftQuotient H) : u z = (X.D.ω n.val : ℂ) * v (Q z) := by
    by_cases hh : H ≤ M.D.ω.ker
    · induction z using Quotient.inductionOn with
      | h x =>
        dsimp only [u, v]
        rw [weightedOrbit, weightedOrbit, dite_eq_left hh, dite_eq_left (ker.mpr hh)]
        change (M.D.ω x : ℂ) * ((X.D.ω n.val : ℂ) *
            f ((A).point ((rationalTwist M.α).conj x q.val))) =
          _ * ((M.D.ω ((A).group x) : ℂ) * f ((rationalTwist M.α).conj ((A).group x) (R q).val))
        rw [(A).character, (A).orbit, mul_left_comm]
        rfl
    · dsimp only [u, v]
      rw [weightedOrbit, weightedOrbit, dite_eq_right hh, dite_eq_right (mt ker.mp hh)]
      exact (mul_zero _).symm
  have integral : (∫ z, u z ∂m.ν) = (X.D.ω n.val : ℂ) * ((c : ℂ) * ∫ z, v z ∂b.ν) := by
    simp_rw [pointwise]
    rw [integral_const_mul]
    congr 1
    refine (integral_map_equiv («μ» := m.ν) Q.toMeasurableEquiv v).symm.trans ?_
    change (∫ z, v z ∂Measure.map Q m.ν) = _
    rw [hQ, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  change sqrtDiscriminant M.α q.val * (∫ z, u z ∂m.ν) =
    _ * (sqrtDiscriminant M.α (R q).val * (∫ z, v z ∂b.ν))
  rw [integral, L.regularRow_disc]
  ring

variable [CharZero F] (coh : X.D.Coherent)

theorem regularRow_eval_scale (q : Regular M.α) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ (L.RegularVolume n q → c = 1) ∧ ∀ x : M.tests.Q,
      M.tests.eval q ((A).act coh x) = ((X.D.ω n.val : ℂ) * (c : ℂ)) * M.tests.eval (R q) x := by
  obtain ⟨c, hc, hv, hf⟩ := L.regularRow_orbital n q
  refine ⟨c, hc, hv, fun x => ?_⟩
  obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective x
  exact hf f

theorem regularRow_eval (q : Regular M.α) (h : L.RegularVolume n q) (x : M.tests.Q) :
    M.tests.eval q ((A).act coh x) = (X.D.ω n.val : ℂ) * M.tests.eval (R q) x := by
  obtain ⟨c, _, hv, hf⟩ := L.regularRow_eval_scale n coh q
  rw [hf, hv h, NNReal.coe_one, Complex.ofReal_one, mul_one]

end Langlands.Endoscopy.SimultaneousTransfer.SourceLevi
