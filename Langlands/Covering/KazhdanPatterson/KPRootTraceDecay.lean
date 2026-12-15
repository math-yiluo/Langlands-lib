import Langlands.Covering.KazhdanPatterson.KPComparisonCenteredTensor
import Langlands.Covering.KazhdanPatterson.KPLinearJacquetDecay
import Langlands.Covering.KazhdanPatterson.KPJacquetRootSum
import Langlands.Covering.KazhdanPatterson.KPContractingBlockGeometry
import Langlands.Covering.KazhdanPatterson.KPContractingJacquetCharacterProof

/-! # Decay of weighted ordinary root traces on a maximal ray -/

namespace Langlands.KazhdanPatterson

open scoped _root_.Topology
open GeneralLinear (BlockShape)
open JacquetLanglands (IsSquareIntegrable IsRegularSemisimple HasCharacterValue)
open Filter LocalFieldTopology JacquetStar

private theorem sum_translated_roots {F : Type} [Field F] {r n : ℕ} (B : BlockShape r)
    (a : Fin B.length → Fˣ) (j : ℕ) (x : B.Levi F) :
    let z := B.blockScalarLevi F a
    let y := B.leviEmbedding F ((z ^ n) ^ j * x)
    (∀ g : GeneralLinear r F, g ^ n = y → ∃ u : B.Levi F, B.leviEmbedding F u = g) →
    ∀ f : GeneralLinear r F → ℂ, (∑ᶠ (g : GeneralLinear r F) (_ : g ^ n = y), f g) =
      ∑ᶠ t : {v : B.Levi F // v ^ n = x}, f (B.leviEmbedding F (z ^ j * t.val)) := by
  intro z y h f
  let e : {v : B.Levi F // v ^ n = x} → {g : GeneralLinear r F // g ^ n = y} := fun t =>
    ⟨B.leviEmbedding F (z ^ j * t.val), by rw [← map_pow,translate_pow,t.property]⟩
  rw [← finsum_subtype_eq_finsum_cond]
  symm
  refine finsum_comp (g := fun t => f t.val) e ?_
  constructor
  · intro s t he
    exact Subtype.ext (mul_left_cancel (B.leviEmbedding_injective F (congrArg Subtype.val he)))
  · intro g
    obtain ⟨u,hu⟩ := h g.val g.property
    let v := (z ^ j)⁻¹ * u
    have hv : z ^ j * v = u := mul_inv_cancel_left _ _
    have hp : (z ^ j * v) ^ n = (z ^ n) ^ j * x := by
      apply B.leviEmbedding_injective F
      rw [map_pow,hv,hu]
      exact g.property
    rw [translate_pow] at hp
    have he : v ^ n = x := mul_left_cancel hp
    exact ⟨⟨v,he⟩,Subtype.ext ((congrArg (B.leviEmbedding F) hv).trans hu)⟩

/-- Pointwise decay of the normalized root sum, with arbitrary unit phases at
each level and no assumption that the regular tuple is itself a power. -/
def KPRootTraceDecayStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) [NeZero n] (r : ℕ), 0 < r →
    ∀ (B : BlockShape r), B.length = 2 →
    haveI := generalLinear_t2Space F r
    haveI := generalLinear_locallyCompactSpace F r
    haveI := generalLinear_totallyDisconnectedSpace F r
    ∀ (π : SmoothRep.{0,0,0} ℂ (GeneralLinear r F)), π.representation.IsIrreducible →
    ∀ (hs : IsSquareIntegrable π.representation) (b : GeneralLinear r F → ℂ),
    (∀ t, IsRegularSemisimple t → HasCharacterValue π.representation hs.isAdmissible t (b t)) →
    ∀ x : B.Levi F, (∀ i, IsRegularSemisimple (x i)) →
    let z := kpPrefixUniformizerBlocks (F := F) B 1
    let y (j : ℕ) := B.leviEmbedding F ((z ^ n) ^ j * x)
    ∀ S : ℕ → ℂ, (∀ j, IsRegularSemisimple (y j) →
      ∃ w : GeneralLinear r F → ℂ, (∀ t, ‖w t‖ = 1) ∧
      S j = ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = y j),
        (kpWeylDiscriminantFactor t : ℂ) * b t * w t) → Tendsto S atTop (𝓝 0)

set_option maxHeartbeats 1200000 in
theorem kpRootTraceDecay : KPRootTraceDecayStatement := by
  classical
  intro F _ _ _ _ _ n _ r hr B hlen
  have := generalLinear_t2Space F r
  have := generalLinear_locallyCompactSpace F r
  have := generalLinear_totallyDisconnectedSpace F r
  intro π hi hs b hb x hx z y S hS
  have hB : 0 < B.length := by omega
  have : ∀ i, T2Space (GeneralLinear (B.size i) F) := fun _ => generalLinear_t2Space F _
  have : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) := fun _ =>
    generalLinear_locallyCompactSpace F _
  have : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) F) := fun _ =>
    generalLinear_totallyDisconnectedSpace F _
  let a : Fin B.length → Fˣ := fun k => if k.val < 1 then
    (LocalFieldData.ofInstances F).uniformizerUnit else 1
  have ha : StrictMono (fun k => LocalField.residueNormalizedAbsoluteValue F (a k : F)) := by
    intro p q hpq
    simp only [a, ite_eq_left (show p.val < 1 by omega), ite_eq_right (show ¬ q.val < 1 by omega),
      Units.val_one, map_one]
    exact residueNormalizedAbsoluteValue_uniformizerUnit_lt_one (F := F)
  have han : StrictMono (fun k => LocalField.residueNormalizedAbsoluteValue F ((a ^ n) k : F)) := by
    intro p q hpq
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
    exact pow_lt_pow_left₀ (ha hpq) ((LocalField.residueNormalizedAbsoluteValue F).nonneg _) (NeZero.ne n)
  have hzn : B.blockScalarLevi F (a ^ n) = z ^ n := map_pow (B.blockScalarLevi F) a n
  have hg := kpContractingBlockGeometry F n
  let R := {v : B.Levi F // v ^ n = x}
  have ht (t : R) (i) : t.val i ^ n = x i := congrFun t.property i
  have hreg (t : R) (i) : IsRegularSemisimple (t.val i) := (hg.1 _ _ (hx i)).2 _ (ht t i)
  let : ∀ i, Fintype {v : GeneralLinear (B.size i) F // v ^ n = x i} :=
    fun i => (hg.1 _ _ (hx i)).1.fintype
  let e : R → ∀ i, {v : GeneralLinear (B.size i) F // v ^ n = x i} :=
    fun t i => ⟨t.val i,ht t i⟩
  have : Finite R := Finite.of_injective e (fun t s h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))
  let : Fintype R := Fintype.ofFinite R
  have hy : ∀ᶠ j in atTop, IsRegularSemisimple (y j) ∧
      ∀ g : GeneralLinear r F, g ^ n = y j → ∃ u : B.Levi F, B.leviEmbedding F u = g := by
    filter_upwards [hg.2 r B hB (a^n) han x hx] with j hj
    unfold y
    rw [← hzn]
    exact ⟨hj.1,hj.2.1⟩
  choose! w hw using hS
  obtain ⟨hJ,u,d,hu,hd⟩ := kpLinearJacquetDecay F r hr B (by omega) π hi hs
  let v (j : ℕ) (t : R) := B.leviEmbedding F (z ^ j * t.val)
  let f (j : ℕ) (t : GeneralLinear r F) := (kpWeylDiscriminantFactor t : ℂ) * b t * w j t
  have hlim (t : R) : Tendsto (fun j => f j (v j t)) atTop (𝓝 0) := by
    let A := ∏ i, (kpWeylDiscriminantFactor (t.val i) : ℂ)
    have hm : Tendsto (fun j : ℕ => A * (u ^ j * d t.val)) atTop (𝓝 0) := by
      simpa only [zero_mul,mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hu).mul_const (d t.val)).const_mul A
    rw [tendsto_zero_iff_norm_tendsto_zero] at hm ⊢
    refine hm.congr' ?_
    filter_upwards [hg.2 r B hB a ha _ (hreg t),
      (kpContractingJacquetCharacter F r B hB a ha _ (hreg t)).2 π hs.isAdmissible hJ,
      hy] with j hj hj' h
    have eq : (kpWeylDiscriminantFactor (v j t) : ℂ) * b (v j t) = A * (u ^ j * d t.val) := by
      rw [hj' _ _ (hb (v j t) hj.1) (hd _ (hreg t) j),← mul_assoc]
      exact congrArg (· * _) hj.2.2
    change ‖A * (u ^ j * d t.val)‖ = ‖_ * w j (v j t)‖
    rw [norm_mul _ (w j _),(hw j h.1).1,mul_one,eq]
  have hl : Tendsto (fun j => ∑ t : R, f j (v j t)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun t _ => hlim t)
  refine hl.congr' ?_
  filter_upwards [hy] with j hj
  refine Eq.trans ?_ (hw j hj.1).2.symm
  refine Eq.trans ?_ (sum_translated_roots B a j x hj.2 (f j)).symm
  exact (finsum_eq_sum_of_fintype (fun t : R => f j (v j t))).symm

end Langlands.KazhdanPatterson
