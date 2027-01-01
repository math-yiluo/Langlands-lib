import Langlands.Stabilization.Geometric.LocalAuxiliaryCentral
import Langlands.Stabilization.Geometric.LocalCentralAverage

/-! # Equivariant representatives for stable auxiliary orbital values -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.AuxiliaryHeight

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Local HarishChandraSchwartz TraceFormula.Ordinary
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y : StableSpace F}
  {B A : Type} [AddCommGroup B] [AddCommGroup A]
  {H : AuxiliaryHeight Y B} {D : HeightChart (rationalPoints Y.J) A}

/-- Each cut is an auxiliary test with exactly the given stable orbital class. -/
def Represents (u : H.orbital) (f : rationalPoints Y.J → ℂ) : Prop :=
  ∀ b, ∃ g : Y.E.testSpace Y.S.χ,
    g.val = H.chart.cut (HeightChart.point b) f ∧ Y.tests.classOf g = u.val b

theorem Represents.average (u : H.orbital) (s : Finset (rationalPoints Y.J → ℂ))
    (g : (rationalPoints Y.J → ℂ) → (rationalPoints Y.J → ℂ)) (hs : s.Nonempty)
    (hg : ∀ i ∈ s, Represents u (g i)) : Represents u ((s.card : ℂ)⁻¹ • ∑ i ∈ s, g i) := by
  intro b
  choose! k hk he using fun i hi => hg i hi b
  refine ⟨(s.card : ℂ)⁻¹ • ∑ i ∈ s, k i, ?_, ?_⟩
  · rw [Submodule.coe_smul, Submodule.coe_sum, map_smul, map_sum]
    exact congrArg ((s.card : ℂ)⁻¹ • ·) (Finset.sum_congr rfl hk)
  · erw [map_smul Y.tests.classOf, map_sum Y.tests.classOf, Finset.sum_congr rfl he,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    simp [smul_smul, Nat.ne_of_gt (Finset.card_pos.mpr hs)]

theorem Represents.of_slices (u : H.orbital) {f : rationalPoints Y.J → ℂ}
    (h : ∀ b, ∃ g, Represents u g ∧ ∀ x, H.chart.height x = b → f x = g x) :
    Represents u f := by
  intro b
  obtain ⟨g, hg, he⟩ := h b
  obtain ⟨k, hk, hu⟩ := hg b
  refine ⟨k, hk.trans ?_, hu⟩
  funext x
  simp only [HeightChart.cut_apply, HeightChart.point]
  split
  · next hx => rw [he x hx]
  · simp

namespace FullCentre
variable (C : FullCentre Y)

/-- The central character law on stable regular values. -/
def Equivariant (u : H.orbital) : Prop := ∀ (z : C.lifts) (p : Regular Y.φ),
  H.eval (C.shift z p) u = (C.ζ z : ℂ)⁻¹ * H.eval p u

/-- At a fixed projected height the multipliers can be moved into a
compact set without changing their images downstairs. -/
theorem compact_translates (h : H.HeightComparison D)
    (compact : IsCompact {z : C.lifts | D.linear (Additive.ofMul z.val) = 0}) (b : B) :
    ∃ K : Set C.lifts, IsCompact K ∧ ∀ z : C.lifts, H.chart.height z.val = b →
      ∃ c, ∃ w ∈ K, w.val = Y.E.includeCenter c * z.val := by
  have hf (a : A) : IsCompact {z : C.lifts | D.height z.val = a} := by
    by_cases ha : ∃ z : C.lifts, D.height z.val = a
    · obtain ⟨z, rfl⟩ := ha
      convert compact.image (continuous_id.mul_const z) using 1
      ext w
      constructor
      · intro hw
        refine ⟨w / z, ?_, div_mul_cancel _ _⟩
        change D.linear (Additive.ofMul (w / z : C.lifts).val) = 0
        rw [Subgroup.coe_div, ofMul_div, map_sub, sub_eq_zero]
        exact add_left_cancel (show D.height w.val = D.height z.val from hw)
      · rintro ⟨v, hv, rfl⟩
        change D.height (v.val * z.val) = D.height z.val
        rw [height_mul_left, show D.linear (Additive.ofMul v.val) = 0 from hv, add_zero]
    · rw [show {z : C.lifts | D.height z.val = a} = ∅ from
        Set.eq_empty_of_forall_notMem fun z hz => ha ⟨z, hz⟩]
      exact isCompact_empty
  obtain ⟨s, hs, cover⟩ := h.cover b
  refine ⟨_, hs.isCompact_biUnion (fun a _ => hf a), fun z hz => ?_⟩
  obtain ⟨c, he⟩ := cover z.val hz
  have hk : Y.E.includeCenter c ∈ Y.E.project.ker := by
    rw [Y.S.action.kernel]
    exact ⟨c, rfl⟩
  have hw : Y.E.includeCenter c ∈ C.lifts := by
    change Y.E.project (Y.E.includeCenter c) ∈ C.Z
    rw [MonoidHom.mem_ker.mp hk]
    exact C.Z.one_mem
  exact ⟨c, ⟨_, C.lifts.mul_mem hw z.property⟩, mem_iUnion₂.mpr ⟨_, he, rfl⟩, rfl⟩

theorem finite_orbit (h : H.HeightComparison D) (smooth : IsLocallyConstant C.ζ)
    (compact : IsCompact {z : C.lifts | D.linear (Additive.ofMul z.val) = 0})
    (f : H.tests) : (centralTwist.orbit H.chart C.ζ f.val).Finite := by
  obtain ⟨K, hK⟩ := f.property.1
  obtain ⟨L, hL, cover⟩ := C.compact_translates h compact (H.chart.height 1)
  refine centralTwist.finite_orbit H.chart C.ζ smooth hK hL ?_
  intro z hz
  have e : H.chart.height z.val = H.chart.height 1 := by simp [HeightChart.height, hz]
  obtain ⟨c, v, hv, he⟩ := cover z e
  have hk : Y.E.includeCenter c ∈ Y.E.project.ker := by
    rw [Y.S.action.kernel]
    exact ⟨c, rfl⟩
  let w : C.lifts := ⟨Y.E.includeCenter c, by
    change Y.E.project (Y.E.includeCenter c) ∈ C.Z
    rw [MonoidHom.mem_ker.mp hk]
    exact C.Z.one_mem⟩
  refine ⟨v, hv, ?_⟩
  have hw : centralTwist C.ζ w f.val = f.val := by
    funext x
    change (C.ζ w : ℂ) * f.val (Y.E.includeCenter c * x) = f.val x
    rw [H.central f c x, ← C.restrict c w rfl, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
  rw [show v = w * z from Subtype.ext he, ← centralTwist.mul, hw]

theorem represents_twist [CharZero F] {u : H.orbital} (hu : C.Equivariant u)
    (f : H.tests) (hf : H.slices f = u.val) (z : C.lifts) :
    Represents u (centralTwist C.ζ z f.val) := by
  intro b
  let d := H.chart.linear (Additive.ofMul z.val)
  let g : Y.E.testSpace Y.S.χ := ⟨_, f.property.2 (b + d)⟩
  let w : centralPoints Y.J := ⟨z.val, C.central z.property⟩
  refine ⟨(C.ζ z : ℂ) • CentralTranslation.stable Y w g, ?_, ?_⟩
  · funext x
    change (C.ζ z : ℂ) * (HeightChart.point (b + d) (H.chart.height (z.val * x)) *
      f.val (z.val * x)) = HeightChart.point b (H.chart.height x) *
      ((C.ζ z : ℂ) * f.val (z.val * x))
    rw [height_mul_left]
    simp only [HeightChart.point, d, add_left_inj]
    ring
  · refine (orbitalQuotient Y.tests).2 _ _ ?_
    intro i
    let p : Regular Y.φ := i
    have he : Y.tests.classOf g = u.val (b + d) := congrFun hf (b + d)
    have ht : H.height (H.parameter.index (C.shift z p)) = H.height (H.parameter.index p) + d := by
      change H.height (H.fibres.Q.value (Y.E.project (z.val * p.val))) =
        H.height (H.fibres.Q.value (Y.E.project p.val)) + d
      rw [← H.factors, ← H.factors, height_mul_left]
    calc
      _ = (C.ζ z : ℂ) * Y.tests.orbital p (CentralTranslation.stable Y w g) :=
        map_smul (Y.tests.orbital p) (C.ζ z : ℂ) _
      _ = (C.ζ z : ℂ) * Y.tests.eval (C.shift z p) (Y.tests.classOf g) :=
        congrArg ((C.ζ z : ℂ) * ·) (CentralTranslation.stable_orbital Y w p g).symm
      _ = _ := by
        erw [he, H.eval_slice u (b + d) (C.shift z p), H.eval_slice u b p, ht, hu z p]
        simp only [add_left_inj, mul_ite, mul_inv_cancel_left₀ (Circle.coe_ne_zero _), mul_zero]

/-- The law with the initial point in the common regular locus suffices. -/
theorem equivariant_of_common [CharZero F] {V : StableSpace F} (T : TargetLevi V Y)
    {u : H.orbital} (he : ∀ (z : C.lifts) (i : T.W.up.regular),
      H.eval (C.shift z i.val) u = (C.ζ z : ℂ)⁻¹ * H.eval i.val u) :
    C.Equivariant u := by
  intro z p
  let d := H.chart.linear (Additive.ofMul z.val)
  let w : centralPoints Y.J := ⟨z.val, C.central z.property⟩
  have ht (q : Regular Y.φ) :
      H.height (H.parameter.index (C.shift z q)) = H.height (H.parameter.index q) + d := by
    change H.height (H.fibres.Q.value (Y.E.project (z.val * q.val))) =
      H.height (H.fibres.Q.value (Y.E.project q.val)) + d
    rw [← H.factors, ← H.factors, height_mul_left]
  have es (b : B) : CentralTranslation.stableMap Y w (u.val (b + d)) =
      (C.ζ z : ℂ)⁻¹ • u.val b := by
    apply StableRestriction.eq_of_eval T.W Y.s Y.coherent Y.central stableSeparation
    intro i
    erw [CentralTranslation.stable_eval Y w i.val, map_smul (Y.tests.eval i.val),
      H.eval_slice u (b + d) (C.shift z i.val), H.eval_slice u b i.val, ht, he z i]
    simp only [add_left_inj, smul_eq_mul, mul_ite, mul_zero]
  have eq := congrArg (Y.tests.eval p) (es (H.height (H.parameter.index p)))
  erw [CentralTranslation.stable_eval Y w p, map_smul (Y.tests.eval p),
    H.eval_slice u _ (C.shift z p), ht] at eq
  simp only [ite_true, smul_eq_mul] at eq
  exact eq

variable [TotallyDisconnectedSpace (rationalPoints Y.J)]

/-- Equivariance of regular orbital values suffices for a single equivariant
representative with compact support on all full height fibres. -/
theorem mem_orbital_iff [CharZero F] (h : H.HeightComparison D) (smooth : IsLocallyConstant C.ζ)
    (compact : IsCompact {z : C.lifts | D.linear (Additive.ofMul z.val) = 0})
    (u : H.orbital) : u ∈ C.orbital h ↔ C.Equivariant u := by
  constructor
  · intro hu
    exact C.equivariant h ⟨u, hu⟩
  intro hu
  obtain ⟨f, hf⟩ := u.property
  obtain ⟨K, hk⟩ := f.property.1
  have hc : C.lifts ≤ Subgroup.center (rationalPoints Y.J) := fun _ hz =>
    Subgroup.mem_center_iff.mpr fun x => (SimultaneousTransfer.commute_of_mem_center (C.central hz) x).eq.symm
  obtain ⟨g, he, hl, hg⟩ := centralTwist.exists_equivariant H.chart C.ζ hc hk
    (C.finite_orbit h smooth compact f) (Represents u) (Represents.average u)
    (C.represents_twist hu f hf)
  have hr := Represents.of_slices u hg
  have gm : g ∈ H.tests := by
    refine ⟨hl, fun b => ?_⟩
    obtain ⟨k, e, _⟩ := hr b
    rw [← e]
    exact k.property
  let G : C.tests D := ⟨⟨g, h.mem_ac ⟨g, gm⟩⟩, he⟩
  refine ⟨G, Subtype.ext ?_⟩
  funext b
  obtain ⟨k, e, eq⟩ := hr b
  refine Eq.trans ?_ eq
  apply congrArg Y.tests.classOf
  exact Subtype.ext e.symm

end FullCentre
end Langlands.Stabilization.Geometric.AuxiliaryHeight
