import Langlands.Covering.KazhdanPatterson.KPTracePairReduction
import Langlands.BaseChange.RegularSemisimpleLevi
import Langlands.BaseChange.LeviClassSystem

/-! # The real Levi with a final block of size two -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open GeneralLinear KTheory NumberField WeilHilbertSymbol BaseChange TraceFormula QuotientIntegration
open JacquetLanglands _root_.MeasureTheory _root_.MeasureTheory.Measure
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open scoped Classical CompactlySupported Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction realSpinKPTopology realSpinKP_isTopologicalGroup
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open _root_.Polynomial
open KPArchRadial

/-- The ordered decomposition into the first `k` and the last two coordinates. -/
def realPairShape (k : ℕ) [NeZero k] : BlockShape (k + 2) where
  length := 2
  size := ![k, 2]
  positive := by
    intro i
    fin_cases i
    · exact NeZero.pos k
    · exact zero_lt_two
  sum_eq := by rw [Fin.sum_univ_two]; rfl

variable {k : ℕ} [NeZero k] {c : ℤ}
local notation "B" => realPairShape k
local notation "G" => GeneralLinear (k + 2) ℝ
local notation "Y" => GeneralLinear k ℝ
local notation "V" => GeneralLinear 2 ℝ

/-- Product coordinates for the two factors of the real Levi. -/
def realPairLevi (k : ℕ) [NeZero k] :
    (GeneralLinear k ℝ × GeneralLinear 2 ℝ) ≃ₜ* (realPairShape k).Levi ℝ := by
  let H := fun i : Fin 2 => GeneralLinear ((realPairShape k).size i) ℝ
  let e : (∀ i, H i) ≃ₜ* H 0 × H 1 :=
    { toMulEquiv := { (Homeomorph.piFinTwo H).toEquiv with map_mul' := fun _ _ => rfl }
      continuous_toFun := (Homeomorph.piFinTwo H).continuous
      continuous_invFun := (Homeomorph.piFinTwo H).symm.continuous }
  exact e.symm

@[simp] theorem realPairLevi_zero (y : Y) (v : V) : realPairLevi k (y,v) (0 : Fin 2) = y := rfl
@[simp] theorem realPairLevi_one (y : Y) (v : V) : realPairLevi k (y,v) (1 : Fin 2) = v := rfl

/-- Block diagonal element with final block `v`. -/
def realPairBlock (y : Y) (v : V) : G := (B).leviEmbedding ℝ (realPairLevi k (y,v))

theorem realPairBlock_mul (y z : Y) (v w : V) :
    realPairBlock (y * z) (v * w) = realPairBlock y v * realPairBlock z w := by
  unfold realPairBlock
  rw [← Prod.mk_mul_mk, map_mul, map_mul]

theorem realPairBlock_one : realPairBlock (1 : Y) 1 = 1 := by
  change (B).leviEmbedding ℝ (realPairLevi k 1) = 1
  rw [map_one, map_one]

theorem realPairBlock_inv (y : Y) (v : V) :
    realPairBlock y⁻¹ v⁻¹ = (realPairBlock y v)⁻¹ := by
  change (B).leviEmbedding ℝ (realPairLevi k (y,v)⁻¹) = _
  rw [map_inv, map_inv]; rfl

theorem realPairBlock_pow (y : Y) (v : V) (n : ℕ) :
    (realPairBlock y v) ^ n = realPairBlock (y ^ n) (v ^ n) := by
  induction n with
  | zero => simp only [pow_zero, realPairBlock_one]
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, realPairBlock_mul]

theorem continuous_realPairBlock : Continuous (fun p : Y × V => realPairBlock p.1 p.2) :=
  ((B).leviEmbeddingContinuous ℝ).continuous.comp (realPairLevi k).continuous

theorem realPairBlock_charpoly (y : Y) (v : V) :
    (realPairBlock y v).val.charpoly = y.val.charpoly * v.val.charpoly := by
  unfold realPairBlock
  rw [charpoly_leviEmbedding]
  exact Fin.prod_univ_two (fun i : Fin 2 => (realPairLevi k (y,v) i).val.charpoly)

theorem realPairBlock_regular {y : Y} {v : V} (h : IsRegularSemisimple (realPairBlock y v)) :
    IsRegularSemisimple y ∧ IsRegularSemisimple v := by
  unfold IsRegularSemisimple at *
  rw [realPairBlock_charpoly] at h
  exact ⟨h.of_dvd (dvd_mul_right _ _), h.of_dvd (dvd_mul_left _ _)⟩

private theorem realize_degree {m n : ℕ} (h : m = n) (y : GeneralLinear m ℝ) :
    ∃ z : GeneralLinear n ℝ, z.val.charpoly = y.val.charpoly := by
  subst n
  exact ⟨y,rfl⟩

private theorem pair_cofactor {x : G} {p : ℝ[X]} {w : ℂ} (hx : IsRegularSemisimple x)
    (hp : p.Monic) (he : x.val.charpoly = p * kpTraceQuadratic w) :
    ∃ y : Y, y.val.charpoly = p := by
  have hd : p.natDegree = k := by
    have h := congrArg natDegree he
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      hp.natDegree_mul (kpTraceQuadratic_monic w), kpTraceQuadratic_natDegree] at h
    omega
  obtain ⟨_,m,_,hm,_⟩ := exists_twoBlock_of_charpoly_mul x hx hp (kpTraceQuadratic_monic w)
    he (hd.symm ▸ NeZero.pos k) (by omega)
  obtain ⟨y,hy⟩ := realize_degree (m := p.natDegree) hd (m (0 : Fin 2))
  exact ⟨y, hy.trans hm⟩

private theorem pair_quadratic (w : ℂ) (hi : w.im ≠ 0) (hr : w.re ≠ 0) :
    ∃ v : V, v.val.charpoly = kpTraceQuadratic w ∧ IsComplexScalar v ∧
      v.val 0 1 ≠ 0 ∧ v.val.trace ≠ 0 ∧ realSpinSignTwo v = kpTraceRealSign w.re := by
  have hd : (!![w.re,w.im;-w.im,w.re]).det = w.re ^ 2 + w.im ^ 2 := by
    simp [Matrix.det_fin_two, sq, sub_eq_add_neg]
  have hd' : 0 < w.re ^ 2 + w.im ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)
  let v := Matrix.GeneralLinearGroup.mkOfDetNeZero !![w.re,w.im;-w.im,w.re] (hd.symm ▸ hd'.ne')
  have hv : v.val = !![w.re,w.im;-w.im,w.re] := rfl
  have ht : v.val.trace = 2 * w.re := by simp [hv, Matrix.trace, Fin.sum_univ_two, two_mul]
  refine ⟨v,?_,by simp [hv, IsComplexScalar],hi,by rw [ht]; exact mul_ne_zero two_ne_zero hr,?_⟩
  · rw [Matrix.charpoly_fin_two, ht, hv, hd, kpTraceQuadratic]
  · simp [realSpinSignTwo, kpTraceRealSign, hv, hd, hd']

theorem charpoly_triangle_real (a b : ℝˣ) (z : ℝ) :
    (triangle a b z).val.charpoly = (X - C (a : ℝ)) * (X - C (b : ℝ)) := by
  rw [Matrix.charpoly_fin_two]
  simp [triangle_val, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- Matching for one elliptic two-dimensional block follows from matching for
positive split replacements outside a finite set with the same first block. -/
def RealSpinBlockStep (k : ℕ) [NeZero k] (c : ℤ) : Prop :=
  ∀ (f : C_c(GeneralLinear (k+2) ℝ,ℂ)) (u : (realSpinKPCocycle (k+2) c).Extension → ℂ),
    (realSpinKPModel (k+2) c).IsAbelPair f u →
    ∀ (y : GeneralLinear k ℝ) (v : GeneralLinear 2 ℝ),
      IsRegularSemisimple (realPairBlock y v) → IsRegularSemisimple ((realPairBlock y v) ^ 2) →
      IsComplexScalar v → v.val 0 1 ≠ 0 → v.val.trace ≠ 0 →
      ∀ (s : ℤˣ) (S : Finset ℝ),
        (∀ a b : ℝˣ, 0 < (a : ℝ) → 0 < (b : ℝ) → a ≠ b → (a : ℝ) ∉ S → (b : ℝ) ∉ S →
          let d := realPairBlock y (triangle a b 0)
          IsRegularSemisimple d ∧ IsRegularSemisimple (d ^ 2) ∧ RealSpinMatchAt c f u d s) →
        RealSpinMatchAt c f u (realPairBlock y v) (s * realSpinSignTwo v)

theorem RealSpinBlockStep.pairStep (step : RealSpinBlockStep k c) : RealSpinPairStep (k+2) c := by
  intro f u h x p w hx hx' hp hi hr he s S hS
  obtain ⟨y,hy⟩ := pair_cofactor hx hp he
  obtain ⟨v,hv,hc,hn,ht,hs⟩ := pair_quadratic w hi hr
  have hb : (realPairBlock y v).val.charpoly = x.val.charpoly := by
    rw [realPairBlock_charpoly, hy, hv, he]
  obtain ⟨g,hg⟩ := exists_matrix_conj_of_charpoly_eq_of_separable _ _ hx hb
  have hg' : g * x * g⁻¹ = realPairBlock y v := Units.ext hg
  apply RealSpinMatchAt.of_conj g⁻¹
  rw [inv_inv, hg', ← hs]
  refine step f u h y v ?_ ?_ hc hn ht s S ?_
  · rw [← hg']
    simpa using isRegularSemisimple_conj hx g⁻¹
  · rw [← hg', _root_.conj_pow]
    simpa using isRegularSemisimple_conj hx' g⁻¹
  intro a b ha hb' hab ha' hb''
  exact hS a b ha hb' (fun e => hab (Units.ext e)) ha' hb'' _ (by
    rw [realPairBlock_charpoly, hy, charpoly_triangle_real])

theorem kpTraceArchPowers_of_blockStep
    (h : ∀ (k : ℕ) [NeZero k] (c : ℤ), RealSpinBlockStep k c) : KPTraceArchPowersStatement := by
  apply kpTraceArchPowers_of_pairStep
  intro k hk c
  let : NeZero k := ⟨hk.ne'⟩
  exact (h k c).pairStep

end Langlands.KazhdanPatterson
