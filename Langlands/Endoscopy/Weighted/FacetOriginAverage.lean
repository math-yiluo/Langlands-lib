import Langlands.Endoscopy.Weighted.FacetOriginFibre
import Langlands.Endoscopy.Weighted.FacetLiftGradeProof
import Langlands.Endoscopy.Weighted.FacetRationalLift
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Averaging in tame parameters on a stable reduction fibre -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.OriginFibre

open LocalGalois LocalGalois.Separable IsLocalRing
open scoped NNReal
universe r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 60000

variable {k : Type r} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}

local notation "K" => SeparableClosure F
local notation "G" => Gal(K/F)
local notation "V" => sepClosureValuation F

private theorem mul_out {H : Type*} [Group H] {N : Subgroup H} [N.Normal] {Y : Type*}
    [MulAction H Y] {y : Y} (hy : ∀ g ∈ N, g • y = y) (g : H) (q : H ⧸ N) :
    g • (Quotient.out q • y) = Quotient.out ((g : H ⧸ N) * q) • y := by
  have hn : (Quotient.out ((g : H ⧸ N) * q))⁻¹ * (g * Quotient.out q) ∈ N := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
  rw [smul_smul, ← mul_inv_cancel_left (Quotient.out ((g : H ⧸ N) * q)) (g * Quotient.out q),
    mul_smul, hy _ hn]

/-- Integral weights of sum one permuted by the quotient. -/
private theorem weights (P : TameGrading B) (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (ho : IsOpen (N : Set G)) (ht : B.tameField.fixingSubgroup ≤ N) :
    ∃ w : G ⧸ N → K, (∑ q, w q) = 1 ∧ (∀ q, V (w q) ≤ 1) ∧
      ∀ g : G, ∀ q, g (w q) = w ((g : G ⧸ N) * q) := by
  classical
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨c, hc, hs⟩ := B.exists_residueAut_average N ho ht
  let t (q : G ⧸ N) := P.teich (B.residueAut (Quotient.out q) c)
  let a := ∑ q, t q
  have ha : IsUnit a := by
    have e : B.residue (residue (fixedFieldIntegers F) a) = 1 := by
      simp only [a, map_sum, t, P.residue_teich, hs]
    apply (residue_ne_zero_iff_isUnit _).mp
    intro h
    rw [h, map_zero] at e
    exact zero_ne_one e
  let φ : fixedFieldIntegers F →+* K :=
    (sepClosureIntegers F).toSubring.subtype.comp (fixedFieldIntegerInclusion F)
  have hφ (b : fixedFieldIntegers F) : V (φ b) ≤ 1 := (fixedFieldIntegerInclusion F b).property
  have htq (g : G) (d : AlgebraicClosure k) :
      g (φ (P.teich d)) = φ (P.teich (B.residueAut g d)) := by
    have h := LiftGrade.sectionAt_zero_apply (P := P) g d
    simp only [P.sectionAt_val, LiftGrade.power_zero, one_mul] at h
    exact h
  have htg (g : G) (q : G ⧸ N) : g (φ (t q)) = φ (t ((g : G ⧸ N) * q)) := by
    have hn : (Quotient.out ((g : G ⧸ N) * q))⁻¹ * (g * Quotient.out q) ∈ N := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
    unfold t
    rw [htq, ← AlgEquiv.mul_apply, ← map_mul,
      ← mul_inv_cancel_left (Quotient.out ((g : G ⧸ N) * q)) (g * Quotient.out q),
      map_mul, AlgEquiv.mul_apply, hc _ hn]
  have hag (g : G) : g (φ a) = φ a := by
    simp only [a, map_sum, htg]
    exact Equiv.sum_comp (Equiv.mulLeft (g : G ⧸ N)) (fun q => φ (t q))
  have ha' : φ a ≠ 0 := (ha.map φ).ne_zero
  refine ⟨fun q => φ (t q) / φ a, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div, ← map_sum]
    exact div_self ha'
  · intro q
    have e : φ (t q) / φ a = φ (t q * ↑ha.unit⁻¹) := by
      apply (div_eq_iff ha').mpr
      rw [← map_mul, mul_assoc, show ↑ha.unit⁻¹ * a = (1 : fixedFieldIntegers F) from ha.unit.inv_mul, mul_one]
    change V (φ (t q) / φ a) ≤ 1
    rw [e]
    exact hφ _
  · intro g q
    rw [map_div₀, htg, hag]

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F
private local instance : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField F K
private local instance : NormedAlgebra F K := spectralNorm.normedAlgebra F K

/-- The open unit disc in the fixed field of an open subgroup, viewed in the
separable closure with its spectral norm, is compact. -/
theorem compact_slice (N : Subgroup G) (ho : IsOpen (N : Set G)) :
    IsCompact {z : K | V z < 1 ∧ ∀ g ∈ N, g z = z} := by
  let E := IntermediateField.fixedField N
  have he : E.fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨N, N.isClosed_of_isOpen ho⟩ : ClosedSubgroup G)
  have hf : FiniteDimensional F E := (InfiniteGalois.isOpen_iff_finite E).mp (by rw [he]; exact ho)
  let L := E.toSubalgebra.toSubmodule
  have : FiniteDimensional F L := hf
  have : ProperSpace L := FiniteDimensional.proper F _
  have hc : IsCompact ((fun x : L => x.val) '' Metric.closedBall (0 : L) 1) :=
    (isCompact_closedBall _ _).image continuous_subtype_val
  have : IsUltrametricDist K := by
    constructor
    intro x y z
    simp only [dist_eq_norm]
    have hm := (V).map_add (x - y) (y - z)
    rw [sub_add_sub_cancel] at hm
    exact NNReal.coe_le_coe.mpr hm
  have eq : {z : K | V z < 1 ∧ ∀ g ∈ N, g z = z} =
      (fun x : L => x.val) '' Metric.closedBall (0 : L) 1 ∩ Metric.ball (0 : K) 1 := by
    ext z
    constructor
    · rintro ⟨hz, h⟩
      have hz' : ‖z‖ < 1 := NNReal.coe_lt_coe.mpr hz
      refine ⟨⟨⟨z, (IntermediateField.mem_fixedField_iff N z).mpr h⟩, ?_, rfl⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact hz'.le
      · rwa [Metric.mem_ball, dist_zero_right]
    · rintro ⟨⟨z, -, rfl⟩, hz⟩
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact ⟨NNReal.coe_lt_coe.mp hz, (IntermediateField.mem_fixedField_iff N _).mp z.property⟩
  rw [eq]
  exact hc.inter_right (IsUltrametricDist.isClosed_ball _ _)

/-- The open unit polydisc over the fixed field of `N`, in the ambient
coordinate space over the separable closure. -/
def fixedPolydisc (N : Subgroup G) (n : ℕ) : Set (Fin n → K) :=
  {a | ∀ i, V (a i) < 1 ∧ ∀ g ∈ N, g (a i) = a i}

theorem isCompact_fixedPolydisc (N : Subgroup G) (ho : IsOpen (N : Set G)) (n : ℕ) :
    IsCompact (fixedPolydisc N n) := by
  simpa only [fixedPolydisc, Set.pi, Set.mem_ofPred_eq, Set.mem_univ, forall_true_left] using
    (isCompact_univ_pi (fun _ : Fin n => compact_slice N ho))

variable {X : Type u} [MulAction Gal(SeparableClosure F/F) X] {U : Set X}

namespace TameParameters

variable (p : TameParameters B U)

theorem fixed_of_coord {N : Subgroup G} (hle : N ≤ p.level)
    (stable : ∀ g ∈ N, ∀ x ∈ U, g • x ∈ U)
    {x : X} (hx : x ∈ U) (h : ∀ i, ∀ g ∈ N, g (p.f x i) = p.f x i) :
    ∀ g ∈ N, g • x = x := by
  intro g hg
  exact p.bij.injOn (stable _ hg _ hx) hx
    (funext fun i => (p.definedOver g (hle hg) x hx i).trans (h i g hg))

theorem coord_of_fixed {N : Subgroup G} (hle : N ≤ p.level)
    {x : X} (hx : x ∈ U) (h : ∀ g ∈ N, g • x = x) :
    ∀ i, ∀ g ∈ N, g (p.f x i) = p.f x i := by
  intro i g hg
  rw [← p.definedOver g (hle hg) x hx, h _ hg]

/-- Minimize the coordinate displacement for a finite family of translates
among points fixed by an open subgroup of the level preserving `U`. -/
theorem least_displacement {N : Subgroup G} (ho : IsOpen (N : Set G)) (hle : N ≤ p.level)
    (stable : ∀ g ∈ N, ∀ x ∈ U, g • x ∈ U) {Q : Type*} [Fintype Q] (s : Q → G) :
    ∃ x ∈ U, (∀ g ∈ N, g • x = x) ∧ ∃ c : ℝ≥0,
      (∀ q : Q, ∀ i, V (p.f (s q • x) i - p.f x i) ≤ c) ∧
      (0 < c → ∀ y ∈ U, (∀ g ∈ N, g • y = y) →
        (∀ q : Q, ∀ i, V (p.f (s q • y) i - p.f y i) < c) → False) := by
  classical
  let S := fixedPolydisc N p.n
  have hc : IsCompact S := isCompact_fixedPolydisc N ho p.n
  have h0 : (0 : Fin p.n → K) ∈ S := fun i => by simp
  have hex (a) (ha : a ∈ S) : ∃ x ∈ U, p.f x = a := p.bij.surjOn (fun i => (ha i).1)
  obtain ⟨x₀, -, -⟩ := hex _ h0
  have : Nonempty X := ⟨x₀⟩
  let j := Function.invFunOn p.f U
  have hs (a) (ha : a ∈ S) : j a ∈ U ∧ p.f (j a) = a := Function.invFunOn_pos (hex a ha)
  let T (q : Q) (a : Fin p.n → K) := p.f (s q • j a)
  have ht (q : Q) : ContinuousOn (T q) S := by
    suffices LipschitzOnWith 1 (T q) S from this.continuousOn
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have H : ‖T q a - T q b‖₊ ≤ ‖a - b‖₊ := by
      apply pi_nnnorm_le_iff.mpr
      apply p.bound _ _ (hs b hb).1 _ (hs a ha).1
      rw [(hs b hb).2, (hs a ha).2]
      exact fun i => nnnorm_le_pi_nnnorm (a - b) i
    exact NNReal.coe_le_coe.mpr H
  let d (a : Fin p.n → K) := ‖fun q => T q a - a‖₊
  have hd : ContinuousOn d S :=
    (continuousOn_pi.mpr fun q => (ht q).sub continuousOn_id).nnnorm
  obtain ⟨a, ha, hm⟩ := hc.exists_isMinOn ⟨0, h0⟩ hd
  obtain ⟨hx, he⟩ := hs a ha
  refine ⟨j a, hx, p.fixed_of_coord hle stable hx (by rw [he]; exact fun i => (ha i).2), d a, ?_, ?_⟩
  · intro q i
    rw [he]
    exact (nnnorm_le_pi_nnnorm (T q a - a) i).trans (nnnorm_le_pi_nnnorm (fun j => T j a - a) q)
  · intro hpos y hy hfix hylt
    have hyS : p.f y ∈ S := fun i => ⟨p.bij.mapsTo hy i, p.coord_of_fixed hle hy hfix i⟩
    apply (not_lt_of_ge (show d a ≤ d (p.f y) from hm hyS))
    unfold d
    refine (pi_nnnorm_lt_iff hpos).mpr fun q => (pi_nnnorm_lt_iff hpos).mpr fun i => ?_
    have hsy : j (p.f y) = y := p.bij.injOn (hs _ hyS).1 hy (hs _ hyS).2
    change V (p.f (s q • j (p.f y)) i - p.f y i) < d a
    rw [hsy]
    exact hylt q i

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mean_sub {Q : Type u} [Fintype Q] (w a : Q → K) (b : K)
    (hw : ∑ q, w q = 1) :
    (∑ q, w q * (a q - b)) = (∑ q, w q * a q) - b := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]

/-- The error of commuting a Galois translate with an integral affine
combination is strictly smaller than the radius of the configuration. -/
theorem improve {Q : Type u} [Fintype Q] (g : G) (w : Q → K)
    (hw : ∑ q, w q = 1) (hwg : ∀ q, V (g (w q)) ≤ 1)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) (z : Q → X) (hz : ∀ q, z q ∈ U)
    (hmean : ∀ i, p.f y i = ∑ q, w q * p.f (z q) i)
    (heq : ∀ i, p.f y i = ∑ q, g (w q) * p.f (g • z q) i)
    {c : ℝ≥0} (hc : 0 < c) (hd : ∀ i, V (p.f y i - p.f x i) ≤ c)
    (hdz : ∀ q i, V (p.f (z q) i - p.f x i) ≤ c) (i : Fin p.n) :
    V (p.f (g • y) i - p.f y i) < c := by
  obtain ⟨L, hL⟩ := p.linear g x hx c hc
  let u (a : X) := fun j => g (p.f a j - p.f x j)
  have hu : u y = ∑ q, g (w q) • u (z q) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u, hmean,
      ← mean_sub w (fun q => p.f (z q) j) (p.f x j) hw, map_sum, map_mul]
  let e (a : X) := p.f (g • a) i - p.f (g • x) i - L (u a) i
  have eavg : ∑ q, g (w q) * e (z q) = p.f y i - p.f (g • x) i - L (u y) i := by
    have hw' : ∑ q, g (w q) = 1 := by rw [← map_sum, hw, map_one]
    simp only [e, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw', one_mul, ← heq,
      hu, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have he : p.f (g • y) i - p.f y i = e y - ∑ q, g (w q) * e (z q) := by
    rw [eavg]
    unfold e
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  rw [he]
  refine lt_of_le_of_lt ((V).map_sub _ _) (max_lt (hL y hy hd i) ?_)
  apply (V).map_sum_lt' hc
  intro q _
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (hwg q)) (hL _ (hz q) (hdz q) i)

/-- A stable set with tame parameters has a Galois-fixed point. -/
theorem exists_fixed (p : TameParameters B U) (P : TameGrading B) (stable : ∀ g : G, ∀ x ∈ U, g • x ∈ U) :
    ∃ x ∈ U, ∀ g : G, g • x = x := by
  classical
  have : p.level.Normal := p.normal
  have : Finite (G ⧸ p.level) := Subgroup.quotient_finite_of_isOpen p.level p.isOpen
  let : Fintype (G ⧸ p.level) := Fintype.ofFinite _
  obtain ⟨x, hx, hf, c, hd, hm⟩ := p.least_displacement p.isOpen le_rfl
    (fun g _ => stable g) (fun q : G ⧸ p.level => Quotient.out q)
  let z (q : G ⧸ p.level) := Quotient.out q • x
  have hz (q) : z q ∈ U := stable _ _ hx
  have hgz (g : G) (q) : g • z q = z ((g : G ⧸ p.level) * q) := mul_out hf g q
  by_cases hc : c = 0
  · refine ⟨x, hx, fun g => ?_⟩
    have hq (q) : z q = x := by
      apply p.bij.injOn (hz q) hx
      funext i
      exact sub_eq_zero.mp ((V).zero_iff.mp (nonpos_iff_eq_zero.mp ((hd q i).trans_eq hc)))
    exact (congrArg (g • ·) (hq 1).symm).trans ((hgz g 1).trans (hq _))
  have hc' : 0 < c := pos_iff_ne_zero.mpr hc
  obtain ⟨w, hw, hwle, hwg⟩ := weights P p.level p.isOpen p.tame
  let a (i : Fin p.n) := ∑ q, w q * p.f (z q) i
  have ha (i) : V (a i) < 1 := by
    apply (V).map_sum_lt' zero_lt_one
    intro q _
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hwle q)) (p.bij.mapsTo (hz q) i)
  obtain ⟨y, hy, hfy⟩ := p.bij.surjOn ha
  have hmean (i) : p.f y i = ∑ q, w q * p.f (z q) i := congrFun hfy i
  have heq (g : G) (i) : p.f y i = ∑ q, g (w q) * p.f (g • z q) i := by
    simp only [hmean, hwg, hgz]
    exact (Equiv.sum_comp (Equiv.mulLeft (g : G ⧸ p.level)) (fun q => w q * p.f (z q) i)).symm
  have hfix : ∀ g ∈ p.level, g • y = y := by
    apply p.fixed_of_coord le_rfl (fun g _ => stable g) hy
    intro i g hg
    calc
      g (p.f y i) = ∑ q, g (w q) * g (p.f (z q) i) := by rw [hmean, map_sum]; simp only [map_mul]
      _ = p.f y i := by
        rw [heq g]
        exact Finset.sum_congr rfl fun q _ => congrArg (g (w q) * ·)
          (p.definedOver g hg _ (hz q) i).symm
  have hdy (i) : V (p.f y i - p.f x i) ≤ c := by
    rw [hmean, ← mean_sub w (fun q => p.f (z q) i) _ hw]
    apply (V).map_sum_le
    intro q _
    rw [map_mul]
    exact (mul_le_of_le_one_left' (hwle q)).trans (hd q i)
  exfalso
  apply hm hc' y hy hfix
  intro q i
  apply p.improve (Quotient.out q) w hw _ hx hy z hz hmean (heq _) hc' hdy hd i
  intro j
  rw [hwg]
  exact hwle _

end TameParameters
end Langlands.Endoscopy.Weighted.Facet.OriginFibre
