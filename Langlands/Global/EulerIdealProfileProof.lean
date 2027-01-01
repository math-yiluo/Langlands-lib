import Langlands.Global.EulerIdealProfile
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Expansion over finite sets of local corrections -/

noncomputable section

open NumberField
open scoped nonZeroDivisors Classical

namespace Langlands.Global.IdealCount

universe u v

/-- Expand a finite product of absolutely convergent real series. -/
theorem hasSum_pi_mul {V : Type u} [Fintype V] {A : V → Type v} (f : ∀ v, A v → ℝ)
    (hf : ∀ v, Summable (f v)) :
    HasSum (fun a : ∀ v, A v => ∏ v, f v (a v)) (∏ v, ∑' j, f v j) := by
  let P := fun (V : Type u) [Fintype V] => ∀ (A : V → Type v) (f : ∀ v, A v → ℝ),
    (∀ v, Summable (f v)) → HasSum (fun a : ∀ v, A v => ∏ v, f v (a v)) (∏ v, ∑' j, f v j)
  apply Fintype.induction_empty_option (P := P) ?_ ?_ ?_ V A f hf
  · intro U V _ e ih A f hf
    let : Fintype U := Fintype.ofEquiv V e.symm
    rw [← (Equiv.piCongrLeft A e).hasSum_iff, ← e.prod_comp (fun v => ∑' j, f v j)]
    refine (ih (fun u => A (e u)) (fun u => f (e u)) (fun u => hf (e u))).congr_fun fun a => ?_
    simp only [Function.comp_apply]
    rw [← e.prod_comp]
    simp
  · intro A f hf
    simp
  · intro V _ ih A f hf
    have hs := ih (fun v => A (some v)) (fun v => f (some v)) (fun v => hf (some v))
    have hp := (hf none).hasSum.mul hs (((hf none).norm.mul_norm hs.summable.norm).of_norm)
    rw [Fintype.prod_option]
    exact (Equiv.piOptionEquivProd.hasSum_iff.mpr hp).congr_fun fun a => Fintype.prod_option _

private theorem euler_sum {V : Type u} {A : V → Type u} (f : ∀ v, A v → ℝ)
    (hf : ∀ v, Summable (f v)) (h : Summable (fun v => ∑' a, ‖f v a‖)) :
    HasSum (fun z : Σ s : Finset V, ∀ v : s, A v => ∏ v : z.1, f v (z.2 v))
      (∏' v, (1 + ∑' a, f v a)) := by
  let F (z : Σ s : Finset V, ∀ v : s, A v) := ∏ v : z.1, f v (z.2 v)
  have hs (s : Finset V) : HasSum (fun a => ‖F ⟨s, a⟩‖) (∏ v ∈ s, ∑' j, ‖f v j‖) := by
    rw [← Finset.prod_attach]
    refine (hasSum_pi_mul (fun v : s => fun j => ‖f v j‖) (fun v => (hf v).norm)).congr_fun ?_
    intro a
    exact norm_prod _ _
  have hF : Summable F := by
    apply Summable.of_norm
    refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun s => (hs s).summable, ?_⟩
    exact (summable_finsetProd_of_summable_nonneg (fun _ => tsum_nonneg fun _ => norm_nonneg _) h).congr
      (fun s => (hs s).tsum_eq.symm)
  have hb (s : Finset V) : (∑' a, F ⟨s, a⟩) = ∏ v ∈ s, ∑' j, f v j := by
    rw [← Finset.prod_attach]
    exact (hasSum_pi_mul (fun v : s => f v) (fun v => hf v)).tsum_eq
  have hp := hF.sigma.congr hb
  rw [tprod_one_add hp, hF.hasSum_iff, hF.tsum_sigma]
  exact tsum_congr hb

variable {ι : Type v} [Fintype ι] {K : ι → Type u} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
  {t : ∀ i, (K i)ˣ} {y : ∀ i, 𝓞 (K i)}

omit [Fintype ι] in
private theorem mem_box (hy : ∀ i, algebraMap (𝓞 (K i)) (K i) (y i) = (t i).val)
    (J : ∀ i, Ideal (𝓞 (K i))) : inBox J t ↔ ∀ i, y i ∈ J i := by
  apply forall_congr'
  intro i
  rw [← hy, FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨b, hb, he⟩
    rwa [← IsFractionRing.injective (𝓞 (K i)) (K i) he]
  · exact fun h => ⟨_, h, rfl⟩

private theorem point_bound (hy : ∀ i, algebraMap (𝓞 (K i)) (K i) (y i) = (t i).val) :
    ∃ C : ℝ, ∀ J : ∀ i, Ideal (𝓞 (K i)), inBox J t → 1 ≤ C * boxMass J := by
  let P (i : ι) := Ideal.span {y i}
  have hp (i : ι) : 0 < Ideal.absNorm (P i) := by
    apply Nat.pos_of_ne_zero
    intro h
    have h0 := Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp h)
    exact (t i).ne_zero (by rw [← hy i, h0, map_zero])
  refine ⟨∏ i, (Ideal.absNorm (P i) : ℝ), fun J hJ => ?_⟩
  unfold boxMass
  rw [← Finset.prod_mul_distrib]
  refine Finset.one_le_prod₀ ?_
  intro i _
  have hd : Ideal.absNorm (J i) ∣ Ideal.absNorm (P i) := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr ((mem_box hy J).mp hJ i))
  have hpos : 0 < (Ideal.absNorm (J i) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hd (hp i)
  rw [← div_eq_mul_inv, one_le_div hpos]
  exact_mod_cast Nat.le_of_dvd (hp i) hd

private theorem point_euler {V : Type u} {A : V → Type u}
    (J : ∀ v, A v → ∀ i, Ideal (𝓞 (K i))) (d : ∀ v, A v → ℝ)
    (hs : ∀ v, Summable (fun a => d v a * boxMass (J v a)))
    (hm : Summable (fun v => ∑' a, ‖d v a * boxMass (J v a)‖))
    (hy : ∀ i, algebraMap (𝓞 (K i)) (K i) (y i) = (t i).val) :
    HasSum (fun z : Σ s : Finset V, ∀ v : s, A v =>
      ∏ v : z.1, if inBox (J v (z.2 v)) t then d v (z.2 v) else 0)
      (∏' v, (1 + ∑' a, if inBox (J v a) t then d v a else 0)) := by
  obtain ⟨C, hC⟩ := point_bound hy
  let f (v : V) (a : A v) := if inBox (J v a) t then d v a else 0
  have h : Summable (fun z : Σ v, A v => ‖d z.1 z.2 * boxMass (J z.1 z.2)‖) :=
    (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun v => (hs v).norm, hm⟩
  have hf : Summable (fun z : Σ v, A v => ‖f z.1 z.2‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (h.mul_left ‖C‖)
    rintro ⟨v,a⟩
    change ‖f v a‖ ≤ ‖C‖ * ‖d v a * boxMass (J v a)‖
    unfold f
    split
    · next ha =>
      rw [norm_mul, mul_left_comm, ← norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) ((hC _ ha).trans (Real.le_norm_self _))
    · rw [norm_zero]
      positivity
  obtain ⟨h1, h2⟩ := (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mp hf
  exact euler_sum f (fun v => (h1 v).of_norm) h2

omit [Fintype ι] in
private theorem product_box {V : Type u} [Fintype V] (J : V → ∀ i, Ideal (𝓞 (K i)))
    (hc : ∀ v w, v ≠ w → ∀ i, IsCoprime (J v i) (J w i))
    (hy : ∀ i, algebraMap (𝓞 (K i)) (K i) (y i) = (t i).val) :
    inBox (fun i => ∏ v, J v i) t ↔ ∀ v, inBox (J v) t := by
  simp_rw [mem_box hy]
  rw [forall_comm (α := V)]
  apply forall_congr'
  intro i
  have hp : (↑(Finset.univ : Finset V) : Set V).Pairwise
      (Function.onFun IsCoprime (fun v => J v i)) := fun v _ w _ h => hc v w h i
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hp]
  simp

/-- The Euler expansion on rational tuples and on their ideal masses. -/
theorem eulerIdealProfile : EulerIdealProfileStatement.{u,v} := by
  intro ι _ K _ _ V A J d hJ hc hs hm
  let Z := Σ s : Finset V, ∀ v : s, A v
  let L (z : Z) (i : ι) := ∏ v : z.1, J v (z.2 v) i
  have hL (z : Z) (i : ι) : L z i ≠ ⊥ := by
    change (∏ v : z.1, J v (z.2 v) i) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr fun v _ => hJ v _ i
  let I (z : Z) (i : ι) : (FractionalIdeal (𝓞 (K i))⁰ (K i))ˣ :=
    Units.mk0 (↑(L z i)) (FractionalIdeal.coeIdeal_ne_zero.mpr (hL z i))
  let c (z : Z) := ∏ v : z.1, d v (z.2 v)
  refine ⟨Z, I, c, ?_, fun t => ?_⟩
  · refine (euler_sum (fun v a => d v a * boxMass (J v a)) hs hm).congr_fun ?_
    intro z
    rw [Finset.prod_mul_distrib]
    apply congrArg (c z * ·)
    unfold boxMass
    rw [Finset.prod_comm (s := Finset.univ (α := ↥z.1))]
    apply Finset.prod_congr rfl
    intro i _
    change (FractionalIdeal.absNorm (↑(L z i) : FractionalIdeal (𝓞 (K i))⁰ (K i)) : ℝ)⁻¹ = _
    rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
    unfold L
    rw [map_prod, Nat.cast_prod, Finset.prod_inv_distrib]
  · unfold idealProfile
    split
    · next ht =>
      have hl (i : ι) : ∃ b : 𝓞 (K i), algebraMap (𝓞 (K i)) (K i) b = (t i).val := by
        obtain ⟨b, _, h⟩ := (FractionalIdeal.mem_coeIdeal _).mp (ht i)
        exact ⟨b, h⟩
      choose y hy using hl
      rw [← (point_euler J d hs hm hy).tsum_eq]
      apply tsum_congr
      intro z
      have he : inBox (L z) t ↔ ∀ v : z.1, inBox (J v (z.2 v)) t :=
        product_box (fun v : z.1 => J v (z.2 v))
          (fun v w h => hc v w (mt Subtype.ext h) _ _) hy
      change (if inBox (L z) t then c z else 0) = _
      rw [Fintype.prod_ite_zero]
      simp only [he, c]
    · next ht =>
      refine (tsum_congr fun z => ?_).trans tsum_zero
      split
      · next h =>
        exfalso
        apply ht
        intro i
        obtain ⟨b, _, hb⟩ := (FractionalIdeal.mem_coeIdeal _).mp
          (show (t i).val ∈ (L z i : FractionalIdeal (𝓞 (K i))⁰ (K i)) from h i)
        exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨b, Submodule.mem_top, hb⟩
      · rfl

end Langlands.Global.IdealCount
