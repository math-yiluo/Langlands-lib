import Langlands.Representation.RealReductive.TwistedOrbitProperStatement
import Langlands.BaseChange.RegularCommutantBaseChange
import Langlands.Shimura.Unitary.HarrisClozelRegularTwistedOrbitClosed
import Langlands.Shimura.Unitary.DefinitePositivity
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Group
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Properness of twisted conjugation over compact regular sets -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open Set _root_.Topology
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => ComplexGroup n

private theorem matrixOf_mul (x y : G) : matrixOf (x * y) = matrixOf x * matrixOf y := rfl
private theorem matrixOf_star (x : G) : matrixOf (star x) = star (matrixOf x) := rfl

attribute [local fun_prop] ClozelRealPlace.continuous_matrixOf

private theorem eq_zero_of_regular_intertwiner {a B X : M} (ha : a.charpoly.Separable)
    (b : G) (hb : Commute (matrixOf b⁻¹) a) (hX : X * a = B * X)
    (hz : X * matrixOf b * star X = 0) : X = 0 := by
  obtain ⟨c, hc⟩ := Langlands.BaseChange.exists_eq_sum_pow_of_commute a ha (matrixOf b⁻¹) hb
  have hintertwines : X * matrixOf b⁻¹ = (∑ k : Fin n, c k • B ^ (k : ℕ)) * X := by
    rw [hc, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right hX (k : ℕ)).eq]
  apply mul_star_self_eq_zero.mp
  calc
    X * star X = (X * matrixOf b⁻¹) * (matrixOf b * star X) := by
      rw [mul_assoc X (matrixOf b⁻¹), ← mul_assoc (matrixOf b⁻¹), ← matrixOf_mul, inv_mul_cancel]
      change X * star X = X * (1 * star X)
      rw [one_mul]
    _ = _ := by rw [hintertwines, mul_assoc, ← mul_assoc X, hz, mul_zero]

private theorem exists_bound_of_congruence {C Q : Set G} (hC : IsCompact C) (hQ : IsCompact Q)
    (hreg : ∀ u ∈ C, ClozelRealPlace.IsRegular (u * u)) (b B : G → G)
    (hb : Continuous b) (hB : Continuous B)
    (hcomm : ∀ u, Commute ((b u)⁻¹) (u * u)) :
    ∃ R : ℝ, ∀ {u v y : G}, u ∈ C → v ∈ Q →
      y * (u * u) = B v * y → y * b u * star y = v → ‖matrixOf y‖ ≤ R := by
  let E : Set (G × G × M) := {p | p.1 ∈ C ∧ p.2.1 ∈ Q ∧ ‖p.2.2‖ = 1 ∧
    p.2.2 * matrixOf (p.1 * p.1) = matrixOf (B p.2.1) * p.2.2}
  have hclosed : IsClosed {p : G × G × M |
      p.2.2 * matrixOf (p.1 * p.1) = matrixOf (B p.2.1) * p.2.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hE : IsCompact E := by
    refine (hC.prod (hQ.prod (isCompact_sphere (0 : M) 1))).of_isClosed_subset ?_ ?_
    · exact (hC.isClosed.preimage continuous_fst).inter
        ((hQ.isClosed.preimage (continuous_fst.comp continuous_snd)).inter
          ((isClosed_eq (by fun_prop) continuous_const).inter hclosed))
    · rintro ⟨u, v, X⟩ ⟨hu, hv, hX, _⟩
      exact ⟨hu, hv, by simpa [Metric.mem_sphere, dist_zero_right] using hX⟩
  let F : G × G × M → ℝ := fun p => ‖p.2.2 * matrixOf (b p.1) * star p.2.2‖
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hF_pos : ∀ p ∈ E, 0 < F p := by
    rintro ⟨u, v, X⟩ ⟨hu, _, hnorm, hX⟩
    apply norm_pos_iff.mpr
    intro hz
    have hc : Commute (matrixOf (b u)⁻¹) (matrixOf (u * u)) :=
      congrArg matrixOf (hcomm u).eq
    have he := eq_zero_of_regular_intertwiner (hreg u hu) (b u) hc hX hz
    rw [he, norm_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨r, hr⟩ := ((hE.image hF).union (isCompact_singleton (x := (1 : ℝ)))).exists_isLeast
    ⟨1, Or.inr rfl⟩
  have hr_pos : 0 < r := by
    rcases hr.1 with ⟨p, hp, rfl⟩ | he
    · exact hF_pos p hp
    · simpa only [mem_singleton_iff.mp he] using (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨D, hD⟩ := (hQ.image continuous_matrixOf).isBounded.exists_norm_le
  refine ⟨Real.sqrt (D / r), ?_⟩
  intro u v y hu hv hintertwines hcongruence
  by_cases hm : matrixOf y = 0
  · simpa only [hm, norm_zero] using Real.sqrt_nonneg (D / r)
  let c : ℝ := ‖matrixOf y‖⁻¹
  have hm_pos : 0 < ‖matrixOf y‖ := norm_pos_iff.mpr hm
  have hc : 0 ≤ c := inv_nonneg.mpr (norm_nonneg _)
  let X := c • matrixOf y
  have hnorm : ‖X‖ = 1 := by
    change ‖c • matrixOf y‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, inv_mul_cancel₀ hm_pos.ne']
  have hX : X * matrixOf (u * u) = matrixOf (B v) * X := by
    dsimp [X]
    rw [smul_mul_assoc, mul_smul_comm]
    exact congrArg (c • ·) (congrArg matrixOf hintertwines)
  have hp : (u, v, X) ∈ E := ⟨hu, hv, hnorm, hX⟩
  have hscale : F (u, v, X) = ‖matrixOf v‖ / ‖matrixOf y‖ ^ 2 := by
    calc
      _ = ‖(c * c) • matrixOf (y * b u * star y)‖ := by
        change ‖(c • matrixOf y) * matrixOf (b u) * star (c • matrixOf y)‖ = _
        rw [star_smul, star_trivial, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
          smul_smul, matrixOf_mul, matrixOf_mul, matrixOf_star]
      _ = _ := by
        rw [hcongruence, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc hc)]
        simp only [c, div_eq_mul_inv, pow_two]
        ring
  have hmin : r ≤ ‖matrixOf v‖ / ‖matrixOf y‖ ^ 2 :=
    hscale ▸ hr.2 (Or.inl ⟨(u, v, X), hp, rfl⟩)
  have hRD : r * ‖matrixOf y‖ ^ 2 ≤ D :=
    ((le_div_iff₀ (pow_pos hm_pos 2)).mp hmin).trans (hD _ ⟨v, hv, rfl⟩)
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hr_pos).mpr (by simpa only [mul_comm] using hRD))

private theorem isCompact_units_of_matrix_norm_bounds (R S : ℝ) :
    IsCompact {x : G | ‖matrixOf x‖ ≤ R ∧ ‖matrixOf x⁻¹‖ ≤ S} := by
  let e := Homeomorph.piUnique (fun _ : Unit => M)
  let E := e.prodCongr (MulOpposite.opHomeomorph.symm.trans e)
  have hE := E.isClosedEmbedding.comp
    (Units.isClosedEmbedding_embedProduct (α := MatrixAlgebra n))
  have hK := hE.isCompact_preimage ((isCompact_closedBall (0 : M) R).prod
    (isCompact_closedBall (0 : M) S))
  convert hK using 1
  ext x
  change (‖matrixOf x‖ ≤ R ∧ ‖matrixOf x⁻¹‖ ≤ S) ↔
    (matrixOf x ∈ Metric.closedBall 0 R ∧ matrixOf x⁻¹ ∈ Metric.closedBall 0 S)
  simp [Metric.mem_closedBall, dist_zero_right]

/-- Twisted conjugation is proper over a compact subset of the compact group whose
points have regular norm, and its image over this subset is closed. -/
theorem twistedOrbitProper (n : ℕ) : TwistedOrbitProperStatement n := by
  intro σ J hJ hσ C hC hunit hreg
  have hJJ : J * J = 1 := by simpa using (hσ 1).symm
  let j : ComplexGroup n := ⟨fun _ => J, fun _ => J, funext fun _ => hJJ, funext fun _ => hJJ⟩
  have hj_sq : j * j = 1 := Units.ext (funext fun _ => hJJ)
  have hj_star : star j = j := Units.ext (funext fun _ => hJ)
  have hθ (x : ComplexGroup n) : σ.inverseUnits x = j * star x⁻¹ * j := by
    apply Units.ext
    funext i
    cases i
    exact hσ (↑x⁻¹ : MatrixAlgebra n)
  have hstar (t : ComplexGroup n) (ht : t ∈ C) : star t = t⁻¹ := by
    have he := ((compactInvolution n).mem_unitary_iff t).mp (hunit ht)
    have he' : t * star t = 1 := Units.ext (by
      funext i
      have hi := congrFun he i
      change t.val i * signatureAdjoint n n (t.val i) = 1 at hi
      rw [signatureAdjoint_self_apply] at hi
      exact hi)
    exact (mul_eq_one_iff_inv_eq.mp he').symm
  have hj_inv : j⁻¹ = j := (eq_inv_of_mul_eq_one_left hj_sq).symm
  let F : ComplexGroup n × ComplexGroup n → ComplexGroup n :=
    fun p => p.1⁻¹ * p.2 * σ.inverseUnits p.1
  have hF : Continuous F := (continuous_fst.inv.mul continuous_snd).mul
    ((continuous_inverseUnits σ).comp continuous_fst)
  let D : Set (ComplexGroup n × ComplexGroup n) := Prod.snd ⁻¹' C
  have hD : IsClosed D := hC.isClosed.preimage continuous_snd
  let C' := (fun t : ComplexGroup n => t * j) '' C
  have hC' : IsCompact C' := hC.image (continuous_id.mul continuous_const)
  have hreg' : ∀ u ∈ C', ClozelRealPlace.IsRegular (u * u) := by
    rintro _ ⟨t, ht, rfl⟩
    have he : σ.twistedNorm t = (t * j) * (t * j) := by
      change t * σ.inverseUnits t = _
      rw [hθ, star_inv, hstar t ht, inv_inv]
      group
    rw [← he]
    exact hreg t ht
  have hcompact : ∀ Q : Set (ComplexGroup n), IsCompact Q → IsCompact (D ∩ F ⁻¹' Q) := by
    intro Q hQ
    let Q' := (fun w : ComplexGroup n => w * j) '' Q
    have hQ' : IsCompact Q' := hQ.image (continuous_id.mul continuous_const)
    let Qinv := (fun w : ComplexGroup n => w⁻¹) '' Q'
    have hQinv : IsCompact Qinv := hQ'.image continuous_inv
    obtain ⟨S, hS⟩ := exists_bound_of_congruence hC' hQ' hreg' id
      (fun v => v * (star v)⁻¹) continuous_id (by fun_prop)
      (fun u => by change u⁻¹ * (u * u) = (u * u) * u⁻¹; group)
    obtain ⟨R, hR⟩ := exists_bound_of_congruence hC' hQinv hreg' Inv.inv
      (fun v => star v * v⁻¹) continuous_inv (by fun_prop)
      (fun u => by change (u⁻¹)⁻¹ * (u * u) = (u * u) * (u⁻¹)⁻¹; group)
    refine ((isCompact_units_of_matrix_norm_bounds R S).prod hC).of_isClosed_subset
      (hD.inter (hQ.isClosed.preimage hF)) ?_
    rintro ⟨x, t⟩ ⟨ht : t ∈ C, hw : F (x, t) ∈ Q⟩
    let u := t * j
    let v := F (x, t) * j
    let y := x⁻¹
    have hu : u ∈ C' := ⟨t, ht, rfl⟩
    have hv : v ∈ Q' := ⟨F (x, t), hw, rfl⟩
    have hu_star : star u = u⁻¹ := by
      dsimp [u]
      rw [star_mul, hj_star, hstar t ht, mul_inv_rev, hj_inv]
    have he : y * u * star y = v := by
      change y * (t * j) * star y = (y * t * σ.inverseUnits x) * j
      rw [hθ]
      calc
        _ = (y * (t * j) * star y) * (j * j) := by rw [hj_sq, mul_one]
        _ = _ := by dsimp only [y]; group
    have hintertwines : y * (u * u) = (v * (star v)⁻¹) * y := by
      rw [← he, star_mul, star_mul, star_star, hu_star]
      group
    have hS' := hS hu hv hintertwines he
    have hv_inv : v⁻¹ ∈ Qinv := ⟨v, hv, rfl⟩
    have he' : (star y)⁻¹ * u⁻¹ * star ((star y)⁻¹) = v⁻¹ := by
      rw [← he]
      simp only [star_inv, star_star]
      group
    have hintertwines' : (star y)⁻¹ * (u * u) = (star v⁻¹ * (v⁻¹)⁻¹) * (star y)⁻¹ := by
      rw [← he]
      simp only [star_inv, inv_inv, star_mul, star_star, hu_star]
      group
    have hR' := hR hu hv_inv hintertwines' he'
    refine ⟨⟨?_, hS'⟩, ht⟩
    simpa only [star_inv, matrixOf_star, norm_star, y, inv_inv] using hR'
  refine ⟨hcompact, ?_⟩
  let f : D → ComplexGroup n := F ∘ Subtype.val
  have hProper : IsProperMap f := isProperMap_iff_isCompact_preimage.mpr
    ⟨hF.comp continuous_subtype_val, fun Q hQ => by
      change IsCompact ((Subtype.val : D → _) ⁻¹' (F ⁻¹' Q))
      have hpre : (Subtype.val : D → _) ⁻¹' D = univ := eq_univ_of_forall (fun p => p.property)
      simpa only [Set.preimage_inter, hpre, Set.univ_inter]
        using hD.isClosedEmbedding_subtypeVal.isCompact_preimage (hcompact Q hQ)⟩
  convert hProper.isClosedMap univ isClosed_univ using 1
  ext g
  constructor
  · intro hg
    obtain ⟨t, ht, hx⟩ := mem_iUnion₂.mp hg
    obtain ⟨x, _, he⟩ := hx
    exact ⟨⟨(x, t), ht⟩, trivial, he⟩
  · rintro ⟨⟨⟨x, t⟩, ht⟩, _, he⟩
    exact mem_iUnion₂.mpr ⟨t, ht, x, Subgroup.mem_top x, he⟩

end Langlands.RealReductive
