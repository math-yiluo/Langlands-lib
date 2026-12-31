import Langlands.Stabilization.Local.WeightedPadic.ChamberFactorization
import Langlands.Stabilization.Local.WeightedPadic.FixedCoordinates
import Langlands.Stabilization.Local.WeightedPadic.TwistIdentity
import Langlands.Stabilization.Local.Weighted.LeviHeightProof
import Langlands.Stabilization.Local.SpectralMeasureProof
import Langlands.LinearAlgebra.GMFamilyWallWeights

/-! # Wall twists of standard integrals between adjacent chambers -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances ComplexTwist
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {C : RationalChambers L e R a}
  {P Q : ↥(parabolics R a)} {v : a} {l : StrongDual ℝ a}

namespace RationalChambers
open Weighted

private theorem compact_height (k : L.L.chart.K) : (twistedHeight X.α).height k.val = 0 := by
  let : CompactSpace L.L.chart.K := isCompact_iff_compactSpace.mp L.L.chart.compact
  have h : IsLocallyConstant (twistedHeight X.α).height :=
    (twistedHeight X.α).loc.comp ((twistedHeight X.α).origin + ·)
  have hf := (h.comp_continuous (continuous_subtype_val (p := (· ∈ L.L.chart.K)))).range_finite
  have hp (n : ℕ) : (twistedHeight X.α).height (k.val ^ n) = n • (twistedHeight X.α).height k := by
    induction n with
    | zero => simpa using (twistedHeight_mul X.α 1 1).symm
    | succ n ih => rw [pow_succ, twistedHeight_mul, ih, succ_nsmul]
  apply Subtype.ext
  change ((twistedHeight X.α).height k).val = 0
  by_contra hn
  have hi : Function.Injective (fun n : ℕ => (n : ℝ) • ((twistedHeight X.α).height k).val) :=
    (smul_left_injective ℝ hn).comp Nat.cast_injective
  apply Set.infinite_range_of_injective hi
  apply (hf.image Subtype.val).subset
  rintro _ ⟨n, rfl⟩
  refine ⟨_, ⟨k ^ n, rfl⟩, ?_⟩
  simp only [Function.comp_apply, Subgroup.coe_pow, hp, Nat.cast_smul_eq_nsmul]
  rfl

private theorem relative_height (b : rationalPoints M.G) (u : (C.chart P).L.chart.U)
    (k : (C.chart P).L.chart.K) (w : (C.chart Q).L.chart.U) (j : (C.chart Q).L.chart.K)
    (h : w.val * j.val = (C.chart P).L.chart.i b * u.val * k.val) :
    (C.realize (e ((twistedHeight M.α).height b)).val).val =
      (C.A.project (localHeight M.G b).toAdd).val := by
  have hr : (C.realize (e ((twistedHeight M.α).height b)).val).val ∈ relativeSpace R a := by
    rw [C.relative, e.symm_apply_apply, leviHeightLinear_point]
    have he : (C.chart P).L.chart.i b = L.L.chart.i b := by
      rw [(C.chart P).L.points, L.L.points]
      exact congrArg (fun f => rationalPoints.map f b) (C.inclusions P)
    have ht := congrArg (twistedHeight X.α).height h
    rw [twistedHeight_mul, twistedHeight_radical, compact_height j, twistedHeight_mul,
      twistedHeight_mul, twistedHeight_radical, compact_height k, he, zero_add, add_zero, add_zero] at ht
    exact ht.symm
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp (centralSpace R).orthogonal_disjoint _ (C.agrees b)
  exact (centralSpace R)ᗮ.sub_mem hr.2 (C.A.project (localHeight M.G b).toAdd).prop.2

/-- A character parallel to the wall takes value one on every height sampled by
an adjacent intertwining integral. -/
theorem wall_phase (hv : IsAdjacentAlong R a P.val Q.val v) (hl : l v = 0)
    (b : rationalPoints M.G) (u : (C.chart P).L.chart.U) (k : (C.chart P).L.chart.K)
    (w : (C.chart Q).L.chart.U) (j : (C.chart Q).L.chart.K)
    (h : w.val * j.val = (C.chart P).L.chart.i b * u.val * k.val) :
    phase (e ((twistedHeight M.α).height b)) (C.shift l) = 1 := by
  have hp := (congrArg (C.A.height P) h).trans (C.A.height_eq P b u k)
  have hq : C.A.height Q (w.val * j.val) = 0 := by
    simpa using C.A.height_eq Q 1 w j
  obtain ⟨c, _, hc⟩ := C.A.positive (w.val * j.val) P Q v hv
  rw [hp, hq, zero_sub] at hc
  have hd : C.realize (e ((twistedHeight M.α).height b)).val =
      Submodule.inclusion (show relativeSpace R a ≤ a from inf_le_left)
        (C.A.project (localHeight M.G b).toAdd) :=
    Subtype.ext (relative_height b u k w j h)
  change -Submodule.inclusion (show relativeSpace R a ≤ a from inf_le_left)
    (C.A.project (localHeight M.G b).toAdd) = c • v at hc
  rw [← hd] at hc
  have he := congrArg l hc
  rw [map_neg, map_smul, hl, smul_zero, neg_eq_zero] at he
  simp only [shift, phase_mk, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    LinearEquiv.coe_coe, he, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

variable {τ : TemperedOmega.{u} M} {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  {m : RadicalMeasure (C.chart P) (C.chart Q)}
  {i : H →ₗ[ℂ] sections (C.chart P) e τ 0} {j : K →ₗ[ℂ] sections (C.chart Q) e τ 0}

private theorem wall_integral (hv : IsAdjacentAlong R a P.val Q.val v) (hl : l v = 0)
    (z : ComplexTwist Λ) (A : H →L[ℂ] K) :
    StandardIntegral (C.chart P) (C.chart Q) e τ m i j (z * ComplexTwist.unitary (C.shift l)) A ↔
      StandardIntegral (C.chart P) (C.chart Q) e τ m i j z A := by
  have he (b : rationalPoints M.G) (u : (C.chart P).L.chart.U) (k : (C.chart P).L.chart.K)
      (w : (C.chart Q).L.chart.U) (k' : (C.chart Q).L.chart.K)
      (h : w.val * k'.val = (C.chart P).L.chart.i b * u.val * k.val) :
      twistValues (z * ComplexTwist.unitary (C.shift l)) (e ((twistedHeight M.α).height b)) =
        twistValues z (e ((twistedHeight M.α).height b)) := by
    change twistValues z _ * phase (e ((twistedHeight M.α).height b)) (C.shift l) = _
    rw [wall_phase hv hl b u k w k' h, mul_one]
  constructor <;> intro ha x k' <;> obtain ⟨f, hf, h⟩ := ha x k' <;>
    refine ⟨f, ?_, h⟩ <;> intro w b u k hh <;>
    simpa only [he b u k w k' hh] using hf w b u k hh

private def rotate {V : Type*} [AddCommGroup V] [Module ℂ V] (δ : ComplexTwist Λ) (p : Λ →₀ V) :
    Λ →₀ V where
  support := p.support
  toFun x := twistValues δ x • p x
  mem_support_toFun x := by
    rw [Finsupp.mem_support_iff]
    exact ⟨fun hx => smul_ne_zero (Units.ne_zero _) hx,
      fun hx h => hx (by rw [h, smul_zero])⟩

omit [Module ℝ E] in
private theorem laurent_rotate {V : Type*} [AddCommGroup V] [Module ℂ V]
    (δ z : ComplexTwist Λ) (p : Λ →₀ V) :
    laurent (rotate δ p) (twistValues z) = laurent p (twistValues (z * δ)) := by
  change (∑ x ∈ p.support, twistValues z x • (twistValues δ x • p x)) =
    ∑ x ∈ p.support, (twistValues z x * twistValues δ x) • p x
  simp only [mul_smul]

omit [Module ℝ E] in
private theorem twist_cont (δ : ComplexTwist Λ) : Continuous (fun z : ComplexTwist Λ => z * δ) := by
  have h : Continuous (twistValues (Λ := Λ)) := continuous_induced_dom
  exact continuous_induced_rng.mpr (continuous_pi fun x =>
    ((continuous_apply x).comp h).mul (continuous_const (y := twistValues δ x)))

private theorem translate (hv : IsAdjacentAlong R a P.val Q.val v) (hl : l v = 0)
    {A : IntertwinerFraction Λ H K}
    (ha : A.Continues (C.chart P) (C.chart Q) e τ m i j) :
    let δ := ComplexTwist.unitary (C.shift l)
    let B : IntertwinerFraction Λ H K := ⟨rotate δ A.num, rotate δ A.den⟩
    B.Continues (C.chart P) (C.chart Q) e τ m i j := by
  intro δ B
  let D := {z | ∃ T, StandardIntegral (C.chart P) (C.chart Q) e τ m i j z T}
  have hr (w : ComplexTwist Λ) : w * δ⁻¹ * δ = w := inv_mul_cancel_right w δ
  have hr' (w : ComplexTwist Λ) : w * δ * δ⁻¹ = w := mul_inv_cancel_right w δ
  have hi (z) : z * δ ∈ D ↔ z ∈ D := exists_congr fun T => wall_integral hv hl z T
  have ht (z) : z * δ ∈ interior D ↔ z ∈ interior D := by
    rw [mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds]
    constructor
    · intro h
      exact Filter.mem_of_superset ((twist_cont δ).continuousAt.preimage_mem_nhds h)
        fun w hw => (hi w).mp hw
    · intro h
      have he : (fun x => x * δ⁻¹) (z * δ) ∈ interior D := by
        simpa only [hr', mem_interior_iff_mem_nhds] using h
      apply Filter.mem_of_superset ((twist_cont δ⁻¹).continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp he))
      intro w hw
      simpa only [hr] using (hi (w * δ⁻¹)).mpr hw
  obtain ⟨⟨w, hw, hn⟩, hh⟩ := ha
  refine ⟨⟨w * δ⁻¹, (ht _).mp (by simpa only [hr] using hw), ?_⟩, ?_⟩
  · change laurent (rotate δ A.den) _ ≠ _
    rwa [laurent_rotate, hr]
  · intro z hz hn
    change laurent (rotate δ A.den) _ ≠ _ at hn
    rw [laurent_rotate] at hn
    apply (wall_integral hv hl z _).mp
    simpa only [B, IntertwinerFraction.value, laurent_rotate] using hh _ ((ht _).mpr hz) hn

private theorem unitary_mul (s t : RealTorus Λ) :
    twistValues (ComplexTwist.unitary s * ComplexTwist.unitary t) = fun x => phase x (s + t) := by
  funext x
  exact (phase_add x s t).symm

private theorem value_eq (x y : H →L[ℂ] K) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (he : b • x = a • y) : b⁻¹ • y = a⁻¹ • x := by
  have h := congrArg (fun z => (b⁻¹ * a⁻¹) • z) he.symm
  simpa only [← mul_smul, inv_mul_cancel_right₀ ha, mul_right_comm _ a⁻¹ b,
    inv_mul_cancel₀ hb, one_mul] using h

set_option maxHeartbeats 650000 in
/-- The adjacent standard integral gives a family invariant under all shifts
parallel to its wall for which the two parameters lie in the regular set. -/
theorem exists_wall [CharZero F] [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]
    (hst : StandardIntertwiningStatement.{u,v,0,0,0}) (hΛ : FullLattice Λ)
    {N : OpenSubgroup (rationalPoints X.G)} (hn : N.toSubgroup ≤ C.baseChart.L.chart.K)
    (hi : FixedBlock (C.chart P) e τ N i) (hj : FixedBlock (C.chart Q) e τ N j)
    (hv : IsAdjacentAlong R a P.val Q.val v) :
    ∃ (A : RealTorus Λ → H →L[ℂ] K) (U : Set (RealTorus Λ)), IsOpen U ∧ Dense U ∧
      IsStandardFamily (C.chart P) (C.chart Q) e τ N U i j A ∧
      ∀ s ∈ U, ∀ l : StrongDual ℝ a, l v = 0 → s + C.shift l ∈ U → A (s + C.shift l) = A s := by
  have hc : CommonLevi (C.chart P) (C.chart Q) :=
    ⟨(C.inclusions P).trans (C.inclusions Q).symm, (C.origins P).trans (C.origins Q).symm,
      (C.A.sameCompact P).trans (C.A.sameCompact Q).symm⟩
  obtain ⟨⟨m⟩, hf, ha⟩ := hst (C.chart P) (C.chart Q) e τ hc hΛ
  obtain ⟨_, _, hp, hq⟩ := hf N
  have hn' (T : ↥(parabolics R a)) : N.toSubgroup ≤ (C.chart T).L.chart.K := by
    change _ ≤ (C.A.parabolic T).chart.K
    rw [C.A.sameCompact T]
    exact hn
  obtain ⟨⟨A, hA, _⟩, huniq⟩ := ha m N i j (hp.of_le_compact (hn' P)) (hq.of_le_compact (hn' Q)) hi hj
  obtain ⟨ho, hd, hu, _⟩ := huniq A hA
  refine ⟨A.imaginary, A.regular, ho, hd, ⟨hi, hj, m, A, hA, Set.Subset.rfl, fun _ _ => rfl⟩, ?_⟩
  intro s hs l hl ht
  have he := hu _ (translate hv hl hA) (ComplexTwist.unitary s)
  simp only [laurent_rotate, unitary_mul] at he
  exact value_eq _ _ _ _ hs.1 ht.1 he

end RationalChambers
end Langlands.Stabilization.Local.WeightedPadic
