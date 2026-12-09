import Langlands.HarmonicAnalysis.UnitConjugation.SmallExponentialSubalgebra
import Langlands.HarmonicAnalysis.UnitConjugation.NormCongruence
import Langlands.Shimura.Unitary.SimilitudeLieAlgebra

/-! # Small exponential charts for local similitude groups -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Metric Set Function _root_.Topology
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped Topology

variable {F A : Type*} [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
    [CompleteSpace F] [NormedRing A] [NormedAlgebra F A] [IsUltrametricDist A]
    [FiniteDimensional F A] [Nontrivial A] (σ : AlgebraInvolution F A)

omit [IsUltrametricDist F] [IsUltrametricDist A] [Nontrivial A] in
private theorem exp_apply_involution (x : A) : σ (NormedSpace.exp x) = NormedSpace.exp (σ x) := by
  let E : A ≃ₗ[F] A := LinearEquiv.ofInvolutive σ.linear σ.involutive
  have hpow (n : ℕ) : σ (x ^ n) = σ x ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, σ.apply_mul, ih, pow_succ']
  simp only [NormedSpace.exp_eq_tsum F]
  change E.toContinuousLinearEquiv (∑' n : ℕ, ((n.factorial : F)⁻¹) • x ^ n) = _
  rw [E.toContinuousLinearEquiv.map_tsum]
  exact tsum_congr fun n => by change σ (_ • _) = _; rw [σ.apply_smul, hpow]

omit [CharZero F] [IsUltrametricDist F] [CompleteSpace F] [IsUltrametricDist A]
    [FiniteDimensional F A] [Nontrivial A] in
private theorem commute_of_exp_commute {r : ℝ} {x y : A}
    (hx : x ∈ closedBall 0 r) (hy : y ∈ closedBall 0 r)
    (hcharts : ∀ S : Subalgebra F A, IsClosed (S : Set A) →
      ∃ e : (closedBall (0 : A) r ∩ (S : Set A) : Set A) ≃ᵢ
          (closedBall (0 : A) r ∩ (S : Set A) : Set A),
        ∀ x, (e x : A) = NormedSpace.exp (x : A) - 1)
    (h : Commute (NormedSpace.exp x) (NormedSpace.exp y)) : Commute x y := by
  have recover (a : A) {z : A} (hz : z ∈ closedBall 0 r)
      (hc : Commute a (NormedSpace.exp z)) : Commute a z := by
    let S := Subalgebra.centralizer F ({a} : Set A)
    obtain ⟨e, he⟩ := hcharts S (Set.isClosed_centralizer _)
    obtain ⟨eA, heA⟩ := hcharts ⊤ isClosed_univ
    let zA : (closedBall (0 : A) r ∩ ((⊤ : Subalgebra F A) : Set A) : Set A) :=
      ⟨z, hz, by simp⟩
    let t : (closedBall (0 : A) r ∩ (S : Set A) : Set A) :=
      ⟨NormedSpace.exp z - 1, (heA zA) ▸ (eA zA).property.1,
        (Subalgebra.mem_centralizer_iff F).mpr (fun b hb => (Set.mem_singleton_iff.mp hb).symm ▸
          (hc.sub_right (Commute.one_right a)).eq)⟩
    let w := e.symm t
    let wA : (closedBall (0 : A) r ∩ ((⊤ : Subalgebra F A) : Set A) : Set A) :=
      ⟨w, w.property.1, by simp⟩
    have hew : NormedSpace.exp (w : A) - 1 = NormedSpace.exp z - 1 :=
      (he w).symm.trans (congrArg Subtype.val (e.apply_symm_apply t))
    have hwz : (w : A) = z := congrArg Subtype.val
      (eA.injective (Subtype.ext ((heA wA).trans (hew.trans (heA zA).symm))))
    exact ((Subalgebra.mem_centralizer_iff F).mp (hwz ▸ w.property.2)) a (Set.mem_singleton a)
  exact recover x hy (recover (NormedSpace.exp y) hx h.symm).symm

/-- The subset of local similitudes whose underlying unit differs from one by an element
of the closed norm ball of radius `r`. -/
def normSimilitudeCongruence {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) : Subgroup σ.similitudes :=
  (normUnitCongruence (R := A) hr hr₁).comap σ.underlyingUnit

omit [CharZero F] [IsUltrametricDist F] [CompleteSpace F] [FiniteDimensional F A] [Nontrivial A] in
theorem isOpen_normSimilitudeCongruence {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    IsOpen (σ.normSimilitudeCongruence hr.le hr₁ : Set σ.similitudes) :=
  (isOpen_normUnitCongruence hr hr₁).preimage (continuous_fst.comp continuous_subtype_val)

omit [CharZero F] [IsUltrametricDist F] [IsUltrametricDist A] in
private theorem isEmbedding_underlyingVal :
    IsEmbedding (fun g : σ.similitudes => (σ.underlyingUnit g : A)) := by
  let : CompleteSpace A := FiniteDimensional.complete F A
  let v : Aˣ → A := Units.val
  let m := Algebra.linearMap F A
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective m (by
    rw [LinearMap.ker_eq_bot]
    exact (algebraMap F A).injective)
  have hm : IsEmbedding m := IsEmbedding.of_leftInverse
    (fun c => LinearMap.congr_fun hπ c) π.continuous_of_finiteDimensional
    m.continuous_of_finiteDimensional
  have hv : IsEmbedding v := Units.isOpenEmbedding_val.isEmbedding
  let graph : A → A × A := fun a => (a, a * σ a)
  have hg : IsEmbedding graph :=
    IsEmbedding.of_leftInverse (fun _ => rfl) continuous_fst
      (continuous_id.prodMk (continuous_id.mul σ.linear.continuous_of_finiteDimensional))
  apply hg.of_comp_iff.mp
  have hcomp : graph ∘ (fun g : σ.similitudes => (g.1.1 : A)) =
      (Prod.map v (m ∘ (Units.val : Fˣ → F))) ∘ (Subtype.val : σ.similitudes → Aˣ × Fˣ) := by
    funext g
    exact Prod.ext rfl ((σ.mem_similitudes_iff g.1).mp g.2)
  change IsEmbedding (graph ∘ (fun g : σ.similitudes => (g.1.1 : A)))
  rw [hcomp]
  exact (hv.prodMap (hm.comp Units.isEmbedding_val₀)).comp IsEmbedding.subtypeVal

/-- On sufficiently small balls the exponential identifies the Lie ball with the
corresponding open subgroup of actual similitudes. The inverse chart is the local logarithm. -/
theorem exists_localSimilitudeExponential :
    ∃ ε > (0 : ℝ), ∀ (r : ℝ) (hr : 0 < r) (hr₁ : r < 1), r ≤ ε →
      ∃ e : closedBall (0 : σ.similitudeLieAlgebra) r ≃ₜ σ.normSimilitudeCongruence hr.le hr₁,
        (∀ x, (σ.underlyingUnit (e x).val : A) = NormedSpace.exp ((x.val : σ.similitudeLieAlgebra) : A)) ∧
        ∀ x y, dist (σ.underlyingUnit (e x).val : A) (σ.underlyingUnit (e y).val : A) = dist x y := by
  let : CompleteSpace A := FiniteDimensional.complete F A
  obtain ⟨ε, hε, H⟩ := smallExponentialSubalgebra (F := F) (A := A)
  have hsigma : Continuous (σ : A → A) := σ.linear.continuous_of_finiteDimensional
  obtain ⟨δ, hδ, hδσ⟩ := Metric.mem_nhds_iff.mp ((hsigma.continuousAt.tendsto)
    (show ball (σ (0 : A)) ε ∈ 𝓝 (σ (0 : A)) from ball_mem_nhds _ hε))
  refine ⟨min ε δ / 2, half_pos (lt_min hε hδ), fun r hr hr₁ hrε => ?_⟩
  have hre : r ≤ ε := (hrε.trans (half_lt_self (lt_min hε hδ)).le).trans (min_le_left _ _)
  have hrd : r < δ := (hrε.trans_lt (half_lt_self (lt_min hε hδ))).trans_le (min_le_right _ _)
  obtain ⟨hconv, hCharts⟩ := H r hr hre
  obtain ⟨hconvε, hChartsε⟩ := H ε hε le_rfl
  have hσball {x : A} (hx : x ∈ closedBall (0 : A) r) : σ x ∈ closedBall (0 : A) ε := by
    have h := hδσ (closedBall_subset_ball hrd hx)
    change σ x ∈ ball (σ (0 : A)) ε at h
    rw [σ.apply_zero] at h
    exact ball_subset_closedBall h
  let S : Subalgebra F A := ⊥
  have hS : IsClosed (S : Set A) := S.toSubmodule.closed_of_finiteDimensional
  obtain ⟨eA, heA⟩ := hCharts ⊤ isClosed_univ
  obtain ⟨eAe, heAe⟩ := hChartsε ⊤ isClosed_univ
  obtain ⟨eSe, heSe⟩ := hChartsε S hS
  have hExpNorm {x : A} (hx : x ∈ closedBall 0 r) : ‖NormedSpace.exp x - 1‖ ≤ r := by
    let xA : (closedBall (0 : A) r ∩ ((⊤ : Subalgebra F A) : Set A) : Set A) :=
      ⟨x, hx, by simp⟩
    have h := (eA xA).property.1
    rwa [mem_closedBall, dist_zero_right, heA] at h
  have memScalar {x : A} (hx : x ∈ closedBall 0 ε) :
      NormedSpace.exp x ∈ S ↔ x ∈ S := by
    constructor
    · intro heS
      let xA : (closedBall (0 : A) ε ∩ ((⊤ : Subalgebra F A) : Set A) : Set A) :=
        ⟨x, hx, by simp⟩
      let yS : (closedBall (0 : A) ε ∩ (S : Set A) : Set A) :=
        ⟨NormedSpace.exp x - 1, (heAe xA) ▸ (eAe xA).property.1, S.sub_mem heS S.one_mem⟩
      let zS := eSe.symm yS
      let zA : (closedBall (0 : A) ε ∩ ((⊤ : Subalgebra F A) : Set A) : Set A) :=
        ⟨zS, zS.property.1, by simp⟩
      have hz : (eAe zA : A) = (eAe xA : A) := by
        rw [heAe, heAe, ← heSe]
        exact congrArg Subtype.val (eSe.apply_symm_apply yS)
      have hz' : (zS : A) = x := congrArg Subtype.val (eAe.injective (Subtype.ext hz))
      exact hz' ▸ zS.property.2
    · intro hxS
      let xS : (closedBall (0 : A) ε ∩ (S : Set A) : Set A) := ⟨x, hx, hxS⟩
      have h := S.add_mem ((heSe xS) ▸ (eSe xS).property.2) S.one_mem
      rwa [sub_add_cancel] at h
  have expMul {x : A} (hx : x ∈ closedBall (0 : A) r) (hc : Commute x (σ x)) :
      NormedSpace.exp (x + σ x) = NormedSpace.exp x * σ (NormedSpace.exp x) := by
    rw [exp_apply_involution, NormedSpace.exp_add_of_commute_of_mem_ball hc (hconv hx)
      (hconvε (hσball hx))]
  have expMatch {x : A} (hx : x ∈ closedBall (0 : A) r) :
      NormedSpace.exp x * σ (NormedSpace.exp x) ∈ S ↔ x ∈ σ.similitudeLieAlgebra := by
    have hxe : x ∈ closedBall (0 : A) ε := closedBall_subset_closedBall hre hx
    have hsum : x + σ x ∈ closedBall (0 : A) ε := by
      rw [mem_closedBall, dist_zero_right] at hxe ⊢
      have hσx : ‖σ x‖ ≤ ε := by simpa only [mem_closedBall, dist_zero_right] using hσball hx
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hxe hσx)
    have hLie : x ∈ σ.similitudeLieAlgebra ↔ x + σ x ∈ S := by
      rw [σ.mem_similitudeLieAlgebra_iff, Algebra.mem_bot]
      exact exists_congr fun _ => eq_comm
    rw [hLie]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp h
      let u := Units.oneSub (-(NormedSpace.exp x - 1))
        (by simpa only [norm_neg] using (hExpNorm hx).trans_lt hr₁)
      have hu : (u : A) = NormedSpace.exp x := by simp [u, Units.val_oneSub]
      have hcomm : Commute (NormedSpace.exp x) (σ (NormedSpace.exp x)) := by
        have hs : (u : A) * σ (NormedSpace.exp x) = algebraMap F A c := by rw [hu, hc]
        have hmul : σ (NormedSpace.exp x) = (↑u⁻¹ : A) * algebraMap F A c := by
          rw [← hs, ← mul_assoc, Units.inv_mul, one_mul]
        rw [hmul, ← hu]
        have hc' : Commute (algebraMap F A c) (u : A) := Algebra.commutes _ _
        exact (Commute.refl (u : A)).units_inv_right.mul_right hc'.symm
      rw [exp_apply_involution] at hcomm
      have hxσ := commute_of_exp_commute hxe (hσball hx) hChartsε hcomm
      exact (memScalar hsum).mp ((expMul hx hxσ) ▸ h)
    · intro h
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp h
      have hcc : Commute x (σ x) := by
        rw [show σ x = algebraMap F A c - x by rw [hc, add_sub_cancel_left]]
        have hcx : Commute (algebraMap F A c) x := Algebra.commutes _ _
        exact hcx.symm.sub_right (Commute.refl x)
      rw [← expMul hx hcc]
      exact (memScalar hsum).mpr h
  let K := σ.normSimilitudeCongruence hr.le hr₁
  let j : K → A := fun g => (σ.underlyingUnit g.val : A)
  have hj : IsEmbedding j := σ.isEmbedding_underlyingVal.comp IsEmbedding.subtypeVal
  let D := closedBall (0 : σ.similitudeLieAlgebra) r
  let i : D → A := fun x => x.val.val
  have hi : IsEmbedding i := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hiBall (x : D) : i x ∈ closedBall (0 : A) r := x.property
  have hLift (x : D) : ∃ g : K, j g = NormedSpace.exp (i x) := by
    let u := Units.oneSub (-(NormedSpace.exp (i x) - 1))
      (by simpa only [norm_neg] using (hExpNorm (hiBall x)).trans_lt hr₁)
    have hu : (u : A) = NormedSpace.exp (i x) := by simp [u, Units.val_oneSub]
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp ((expMatch (hiBall x)).mpr x.val.property)
    have hc₀ : c ≠ 0 := by
      intro hz
      have hprod : (↑(u * σ.units u) : A) = 0 := by
        change (u : A) * σ (u : A) = 0
        rw [hu, ← hc, hz, map_zero]
      exact (u * σ.units u).ne_zero hprod
    let g : σ.similitudes := ⟨(u, Units.mk0 c hc₀),
      (σ.mem_similitudes_iff _).mpr (by simpa only [hu, Units.val_mk0] using hc.symm)⟩
    exact ⟨⟨g, by change ‖(u : A) - 1‖ ≤ r; rw [hu]; exact hExpNorm (hiBall x)⟩, hu⟩
  choose f hf using hLift
  have hsurj : Surjective f := by
    intro g
    let y : (closedBall (0 : A) r ∩ ((⊤ : Subalgebra F A) : Set A) : Set A) :=
      ⟨j g - 1, mem_closedBall.mpr (by rw [dist_zero_right]; exact g.property), by simp⟩
    let x := eA.symm y
    have hEq : NormedSpace.exp (x : A) = j g := by
      apply sub_left_injective (b := (1 : A))
      exact (heA x).symm.trans (congrArg Subtype.val (eA.apply_symm_apply y))
    have hLie : (x : A) ∈ σ.similitudeLieAlgebra := by
      apply (expMatch x.property.1).mp
      rw [hEq]
      exact Algebra.mem_bot.mpr ⟨(g.val.val.2 : F),
        ((σ.mem_similitudes_iff g.val.val).mp g.val.property).symm⟩
    exact ⟨⟨⟨x, hLie⟩, x.property.1⟩, hj.injective ((hf _).trans hEq)⟩
  let k : D → (closedBall (0 : A) r ∩ ((⊤ : Subalgebra F A) : Set A) : Set A) :=
    fun x => ⟨i x, hiBall x, by simp⟩
  have hk : IsEmbedding k := IsEmbedding.subtypeVal.of_comp_iff.mp hi
  have heq : (fun g : K => j g - 1) ∘ f = Subtype.val ∘ eA ∘ k := by
    funext x
    change j (f x) - 1 = (eA (k x) : A)
    rw [hf, heA]
  have hj' : IsEmbedding (fun g : K => j g - 1) := (Homeomorph.subRight (1 : A)).isEmbedding.comp hj
  have hfe : IsEmbedding f := by
    apply hj'.of_comp_iff.mp
    rw [heq]
    exact IsEmbedding.subtypeVal.comp (eA.isometry.isEmbedding.comp hk)
  refine ⟨hfe.toHomeomorphOfSurjective hsurj, hf, fun x y => ?_⟩
  change dist (j (f x)) (j (f y)) = dist x y
  have hDist := eA.dist_eq (k x) (k y)
  change dist (eA (k x) : A) (eA (k y) : A) = dist x y at hDist
  rw [heA, heA, dist_sub_right] at hDist
  rw [hf, hf, hDist]

end Langlands.Shimura.AlgebraInvolution
