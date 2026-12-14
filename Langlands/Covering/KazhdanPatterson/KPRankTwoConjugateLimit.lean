import Langlands.Covering.KazhdanPatterson.KPSemisimpleLiftGeometry
import Langlands.Covering.KazhdanPatterson.LocalCoverMaps
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex
import Langlands.BaseChange.CyclicInductionRegularDensity
import Mathlib.Tactic.Module

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

namespace ConjugateLimit

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Mat" => Matrix (Fin 2) (Fin 2) F

private theorem expansion (n : ℕ) :
    ∃ a b : F × F → F, Continuous a ∧ Continuous b ∧ a (2,1) = 1 - n ∧ b (2,1) = n ∧
      ∀ X : Mat, X ^ n = a (X.trace,X.det) • (1 : Mat) + b (X.trace,X.det) • X := by
  induction n with
  | zero => exact ⟨fun _ => 1, fun _ => 0, continuous_const, continuous_const,
      by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,h1,h2,h⟩ := ih
    refine ⟨fun p => -(b p * p.2), fun p => a p + b p * p.1,
      (hb.mul continuous_snd).neg, ha.add (hb.mul continuous_fst), ?_, ?_, ?_⟩
    · simp [h2]
    · simp only [h1,h2,Nat.cast_succ]; ring
    · intro X
      have he : X * X = X.trace • X - X.det • (1 : Mat) := by
        ext i j
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        fin_cases i <;> fin_cases j <;> simp <;> ring
      rw [pow_succ, h X, Matrix.add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, he]
      module

private theorem root_limit {I : Type*} {l : Filter I} [l.NeBot] {n : ℕ} (hn : (n : F) ≠ 0)
    {x g : I → GeneralLinear 2 F} (hx : Tendsto x l (𝓝 1)) {u : GeneralLinear 2 F}
    (hu : Tendsto (fun i => (g i * x i * (g i)⁻¹) ^ n) l (𝓝 u)) :
    ∃ z, Tendsto (fun i => g i * x i * (g i)⁻¹) l (𝓝 z) := by
  have := LocalFieldTopology.t2Space F
  obtain ⟨a,b,ha,hb,_,h2,h⟩ := expansion (F := F) n
  let y (i : I) := g i * x i * (g i)⁻¹
  let p (i : I) := ((y i).val.trace, (y i).val.det)
  have hv : Continuous (fun x : GeneralLinear 2 F => x.val) := Units.continuous_val
  have hp : Tendsto p l (𝓝 (2,1)) := by
    have he (i) : p i = ((x i).val.trace, (x i).val.det) := by
      simp only [p, y, Units.val_mul, Matrix.trace_mul_cycle (g i).val (x i).val,
        Units.inv_mul, one_mul, Matrix.det_mul]
      rw [mul_right_comm, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_mul]
    simpa only [funext he, Function.comp_def, Units.val_one, Matrix.trace_fin_two,
      Matrix.one_apply_eq, one_add_one_eq_two, Matrix.det_one] using
      ((hv.matrix_trace.prodMk hv.matrix_det).tendsto 1).comp hx
  have hA := (ha.tendsto _).comp hp
  have hB := (hb.tendsto _).comp hp
  have hB0 : b (2,1) ≠ 0 := h2 ▸ hn
  let Z : Mat := (b (2,1))⁻¹ • (u.val - a (2,1) • (1 : Mat))
  have hZ : Tendsto (fun i => (y i).val) l (𝓝 Z) := by
    have h' := (hB.inv₀ hB0).smul (((hv.tendsto u).comp hu).sub
      (hA.smul (tendsto_const_nhds (x := (1 : Mat)))))
    refine h'.congr' ?_
    filter_upwards [hB.eventually_ne hB0] with i hi
    change b (p i) ≠ 0 at hi
    change (b (p i))⁻¹ • ((y i ^ n).val - a (p i) • (1 : Mat)) = (y i).val
    rw [Units.val_pow_eq_pow_val, h]
    exact (by rw [add_comm, add_sub_cancel_right, inv_smul_smul₀ hi] :
      (b (p i))⁻¹ • (a (p i) • (1 : Mat) + b (p i) • (y i).val - a (p i) • (1 : Mat)) = _)
  have hd : Z.det = 1 := tendsto_nhds_unique
    (show Tendsto (fun i => (y i).val.det) l (𝓝 Z.det) from
      (continuous_id.matrix_det.tendsto Z).comp hZ) ((continuous_snd.tendsto _).comp hp)
  let z := Matrix.GeneralLinearGroup.mkOfDetNeZero Z (hd ▸ one_ne_zero)
  exact ⟨z, (BaseChange.isEmbedding_generalLinear_val 2).isInducing.tendsto_nhds_iff.mpr hZ⟩

private theorem lift_filter {I E : Type*} [TopologicalSpace E] [Group E]
    {n : ℕ} (h : PowerMapOpenAtOne E n) {l : Filter I} {x : I → E}
    (hx : Tendsto x l (𝓝 1)) :
    ∃ L : Filter (I × E), map Prod.fst L = l ∧ Tendsto Prod.snd L (𝓝 1) ∧
      ∀ᶠ p in L, p.2 ^ n = x p.1 := by
  let S := {p : I × E | p.2 ^ n = x p.1}
  let L := (l ×ˢ 𝓝 (1 : E)) ⊓ principal S
  refine ⟨L, le_antisymm (tendsto_fst.mono_left inf_le_left) ?_,
    tendsto_snd.mono_left inf_le_left, ?_⟩
  · intro U hU
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp (mem_inf_principal.mp (mem_map.mp hU))
    have he : (fun y : E => y ^ n) '' B ∈ 𝓝 1 := by
      rw [← h]
      exact image_mem_map hB
    filter_upwards [hA, hx he] with i hi hi'
    obtain ⟨y,hy,hyi⟩ := hi'
    exact hAB (a := (i,y)) ⟨hi,hy⟩ hyi
  · exact mem_of_superset (inter_mem_inf (univ_mem (f := l ×ˢ 𝓝 (1 : E)))
      (show S ∈ principal S from mem_principal_self _)) fun _ h => h.2

end ConjugateLimit

universe u v

/-- Convergence of projected conjugates of elements tending to one suffices
for convergence on a locally split cover with bounded coefficient exponent. -/
def KPRankTwoConjugateLimitStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ), (n : F) ≠ 0 → ∀ (A : Type u) [CommGroup A], (∀ a : A, a ^ n = 1) →
    ∀ (σ : CentralTwoCocycle (GeneralLinear 2 F) A) (D : LocalSplitData (projection σ)),
    letI := D.topology
    ∀ (I : Type v) (l : Filter I) (x g : I → σ.Extension), Tendsto x l (𝓝 1) →
      ∀ u : GeneralLinear 2 F, Tendsto (fun i => projection σ (g i * x i * (g i)⁻¹)) l (𝓝 u) →
      ∃ z, Tendsto (fun i => g i * x i * (g i)⁻¹) l (𝓝 z)

open ConjugateLimit in
theorem kpRankTwoConjugateLimit : KPRankTwoConjugateLimitStatement.{u,v} := by
  intro F _ _ _ _ n hn A _ hA σ D
  let := D.topology
  intro I l x g hx u hu
  by_cases hl : l = ⊥
  · exact ⟨1, hl ▸ tendsto_bot⟩
  have he := D.powerMapOpenAtOne (localFieldPowerMapOpenAtOne_generalLinear n hn 2)
  obtain ⟨L,hL,h2,hpow⟩ := lift_filter he hx
  have : L.NeBot := (map_neBot_iff Prod.fst).mp (by rw [hL]; exact ⟨hl⟩)
  let π := projection σ
  let y (p : I × σ.Extension) := g p.1 * p.2 * (g p.1)⁻¹
  have hy : ∀ᶠ p in L, y p ^ n = g p.1 * x p.1 * (g p.1)⁻¹ := by
    filter_upwards [hpow] with p hp
    rw [← hp]
    exact (map_pow (MulAut.conj (g p.1)) p.2 n).symm
  have hc : Tendsto (fun p => (π (g p.1) * π p.2 * (π (g p.1))⁻¹) ^ n) L (𝓝 u) := by
    refine (hu.comp (show Tendsto Prod.fst L l from hL.le)).congr' ?_
    filter_upwards [hy] with p hp
    change π (g p.1 * x p.1 * (g p.1)⁻¹) = _
    rw [← hp, map_pow]
    simp only [y,map_mul,map_inv]
  have hr : Tendsto (fun p => π p.2) L (𝓝 1) := by
    simpa only [map_one, Function.comp_def, π] using (D.continuous_projection.tendsto 1).comp h2
  obtain ⟨z,hz⟩ := root_limit hn hr hc
  refine ⟨kpNthPowerLift σ n z, ?_⟩
  rw [← hL, tendsto_map'_iff]
  refine ((continuous_kpNthPowerLift σ D hA).tendsto z |>.comp hz).congr' ?_
  filter_upwards [hy] with p hp
  change kpNthPowerLift σ n (π (g p.1) * π p.2 * (π (g p.1))⁻¹) = _
  rw [← map_inv, ← map_mul, ← map_mul]
  exact (pow_eq_kpNthPowerLift σ hA (y p)).symm.trans hp

end Langlands.KazhdanPatterson
