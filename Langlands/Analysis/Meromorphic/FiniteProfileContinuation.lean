import Langlands.Analysis.HolomorphicFiniteRank
import Langlands.Analysis.Meromorphic.ContinuationUniqueness
import Langlands.Analysis.Meromorphic.IdentityTheorem
import Langlands.Analysis.Meromorphic.LocalScalarization
import Langlands.Analysis.Meromorphic.ScalarIdentity

/-! # Continuation from a finite family of holomorphic profiles -/

noncomputable section

open Set Filter Matrix
open scoped Manifold Topology

set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

private theorem localDenominators_mul {D U : Set P} (hU : IsOpen U)
    {a f : P → ℂ} (ha : DifferentiableOn ℂ a U) (hf : HasLocalDenominators f D U) :
    HasLocalDenominators (fun z => a z * f z) D U := by
  intro z hz
  obtain ⟨W, hW, hWc, hzW, d, g, hd, hdne, hg, heg⟩ := hf z hz
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp (hW.inter hU) z ⟨hzW, hz⟩
  have hBW := hB.trans inter_subset_left
  have hdne' := exists_ne_zero_of_differentiableOn hW hWc hd hdne
    Metric.isOpen_ball hBW ⟨z, Metric.mem_ball_self hr⟩
  refine ⟨Metric.ball z r, Metric.isOpen_ball, (convex_ball z r).isPreconnected,
    Metric.mem_ball_self hr, d, fun x => a x * g x, hd.mono hBW, hdne',
    (ha.mono (hB.trans inter_subset_right)).mul (hg.mono hBW), ?_⟩
  intro x hx
  rw [mul_left_comm, heg x ⟨hx.1, hBW hx.2⟩]

private theorem localDenominators_add {D U : Set P} {f g : P → ℂ}
    (hf : HasLocalDenominators f D U) (hg : HasLocalDenominators g D U) :
    HasLocalDenominators (fun z => f z + g z) D U := by
  intro z hz
  obtain ⟨W, hW, hWc, hzW, d, F, hd, hdne, hF, heF⟩ := hf z hz
  obtain ⟨Z, hZ, hZc, hzZ, e, G, he, hene, hG, heG⟩ := hg z hz
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp (hW.inter hZ) z ⟨hzW, hzZ⟩
  have hBW := hB.trans inter_subset_left
  have hBZ := hB.trans inter_subset_right
  have hne := exists_mul_ne_zero_of_isOpen_subset hd hW hWc hdne he hZ hZc hene
    Metric.isOpen_ball hBW hBZ ⟨z, Metric.mem_ball_self hr⟩
  refine ⟨Metric.ball z r, Metric.isOpen_ball, (convex_ball z r).isPreconnected,
    Metric.mem_ball_self hr, fun x => d x * e x, fun x => e x * F x + d x * G x,
    (hd.mono hBW).mul (he.mono hBZ), hne,
    ((he.mono hBZ).mul (hF.mono hBW)).add ((hd.mono hBW).mul (hG.mono hBZ)), ?_⟩
  intro x hx
  change (d x * e x) * (f x + g x) = e x * F x + d x * G x
  rw [← heF x ⟨hx.1, hBW hx.2⟩, ← heG x ⟨hx.1, hBZ hx.2⟩]
  ring

private theorem localDenominators_sum {D U : Set P} {J : Type*}
    (s : Finset J) (f : J → P → ℂ) (hf : ∀ j ∈ s, HasLocalDenominators (f j) D U) :
    HasLocalDenominators (fun z => ∑ j ∈ s, f j z) D U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro z _
    exact ⟨univ, isOpen_univ, convex_univ.isPreconnected, mem_univ z,
      fun _ => 1, fun _ => 0, differentiableOn_const 1, ⟨z, mem_univ z, one_ne_zero⟩,
      differentiableOn_const 0, fun _ _ => mul_zero _⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact localDenominators_add (hf j (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem exists_maximal_profile_minor {P J X : Type*} [Fintype J]
    (f : J → P → X → ℂ) {U : Set P} (hU : U.Nonempty) :
    ∃ (m : ℕ) (s : Fin m → J) (x : Fin m → X),
      (∃ z ∈ U, (profileMatrix x (fun j => f (s j) z)).det ≠ 0) ∧
      ∀ z ∈ U, (profileMatrix x (fun j => f (s j) z)).det ≠ 0 →
        ∀ j : J, f j z ∈ Submodule.span ℂ (range fun i => f (s i) z) := by
  classical
  let R (m : ℕ) := ∃ z ∈ U, ∃ s : Fin m → J, LinearIndependent ℂ (fun j => f (s j) z)
  let m := Nat.findGreatest R (Fintype.card J)
  have hle : m ≤ Fintype.card J := Nat.findGreatest_le _
  have hR₀ : R 0 :=
    ⟨hU.choose, hU.choose_spec, Fin.elim0, linearIndependent_empty_type⟩
  have hR : R m := Nat.findGreatest_spec (Nat.zero_le _) hR₀
  have hmax : ¬ R (m + 1) := by
    rintro ⟨z, hz, s, hs⟩
    have hcard : m + 1 ≤ Fintype.card J := by
      have hinj : Function.Injective s := fun i j hij =>
        hs.injective (congrArg (fun k => f k z) hij)
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective s hinj
    exact Nat.not_succ_le_self m (Nat.le_findGreatest hcard ⟨z, hz, s, hs⟩)
  obtain ⟨z, hz, s, hs⟩ := hR
  obtain ⟨x, hx⟩ := exists_profileMatrix_det_ne_zero _ hs
  refine ⟨m, s, x, ⟨z, hz, hx⟩, fun t ht hdet j => ?_⟩
  by_contra hj
  have hi := linearIndependent_of_profileMatrix_det_ne_zero x _ hdet
  apply hmax
  refine ⟨t, ht, Fin.cons j s, ?_⟩
  change LinearIndependent ℂ ((fun k => f k t) ∘ Fin.cons j s)
  rw [Fin.comp_cons]
  exact hi.finCons hj

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] {X J : Type*} [Fintype J]

/-- The adjugate of the profile evaluation matrix applied to the selected values.
For a linear combination of the profiles, the result is its coefficient vector
multiplied by the determinant. -/
def profileAdjugateCoordinates {m : ℕ} (x : Fin m → X)
    (f : Fin m → X → ℂ) (b : X → ℂ) : Fin m → ℂ :=
  (profileMatrix x f).adjugate *ᵥ (fun i => b (x i))

/-- Meromorphic scalar tests of a family that is in the span of finitely many
holomorphic profiles on one open set admit a common holomorphic clearing factor
on the profile domain. The factor is a nontrivial evaluation minor. -/
theorem exists_holomorphic_smul_of_finite_profiles
    (L : X → B →L[ℂ] ℂ) (hL : ∀ b b', (∀ x, L x b = L x b') → b = b')
    (F : P → B) (p : J → P → B) {U D V : Set P}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hD : IsOpen D) (hDd : Dense D)
    (hV : IsOpen V) (hne : V.Nonempty) (hVU : V ⊆ U)
    (hp : ∀ j, DifferentiableOn ℂ (p j) U)
    (hF : ∀ x, IsMeromorphicOn 𝓘(ℂ, P) (fun z => L x (F z)) D)
    (hspan : ∀ z ∈ V ∩ D, (fun x => L x (F z)) ∈
      Submodule.span ℂ (range fun j => fun x => L x (p j z))) :
    ∃ d : P → ℂ, DifferentiableOn ℂ d U ∧ (∃ z ∈ U, d z ≠ 0) ∧
      DifferentiableOn ℂ (fun z => d z • F z) (U ∩ D) := by
  classical
  let f (j : J) (z : P) (x : X) := L x (p j z)
  obtain ⟨m, s, x, hne', hmax⟩ := exists_maximal_profile_minor f (hne.mono hVU)
  let A (z : P) := profileMatrix x (fun j => f (s j) z)
  let d (z : P) := (A z).det
  let b (z : P) (i : Fin m) := L (x i) (F z)
  let C (z : P) := profileAdjugateCoordinates x (fun j => f (s j) z)
    (fun y => L y (F z))
  let G (z : P) := ∑ j, C z j • p (s j) z
  have hA (i j : Fin m) : MDifferentiableOn 𝓘(ℂ, P) 𝓘(ℂ, ℂ) (fun z => A z i j) U :=
    ((L (x i)).differentiable.comp_differentiableOn (hp (s j))).mdifferentiableOn
  have hd : DifferentiableOn ℂ d U := (mdifferentiableOn_det hA).differentiableOn
  have hAdj (i j : Fin m) : DifferentiableOn ℂ (fun z => (A z).adjugate i j) U :=
    (mdifferentiableOn_adjugate hA i j).differentiableOn
  have hchamber (z : P) (hz : z ∈ V ∩ D) (hdz : d z ≠ 0) : d z • F z = G z := by
    have hs : (fun y => L y (F z)) ∈ Submodule.span ℂ (range fun j => f (s j) z) :=
      (Submodule.span_le.mpr (range_subset_iff.mpr (hmax z (hVU hz.1) hdz))) (hspan z hz)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hs
    have hb : b z = A z *ᵥ c := by
      rw [show A z = profileMatrix x (fun j => f (s j) z) from rfl, profileMatrix_mulVec]
      funext i
      simpa only [b, f, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply]
        using (congrFun hc (x i)).symm
    have hC : C z = d z • c := by
      change (A z).adjugate *ᵥ b z = _
      rw [hb, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    have hy (y : X) : L y (F z) = ∑ j, c j • L y (p (s j) z) := by
      simpa only [f, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply]
        using (congrFun hc y).symm
    apply hL
    intro y
    calc
      L y (d z • F z) = d z • L y (F z) := map_smul _ _ _
      _ = d z • ∑ j, c j • L y (p (s j) z) := congrArg (d z • ·) (hy y)
      _ = L y (G z) := by
        rw [show G z = ∑ j, C z j • p (s j) z from rfl, hC, map_sum, Finset.smul_sum]
        simp only [Pi.smul_apply, map_smul, smul_eq_mul, mul_assoc]
  let D' := U ∩ D
  have hD' : IsOpen D' := hU.inter hD
  have hdD' : U ⊆ closure D' := hDd.open_subset_closure_inter hU
  have htest (y : X) := isMeromorphicOn_iff.mp (hF y)
  have hloc (y : X) : HasLocalDenominators (fun z => L y (F z)) D' U := by
    intro z _
    obtain ⟨W, hW, hWc, hzW, e, H, he, hene, hH, heH⟩ := (htest y).2.2.2 z
    exact ⟨W, hW, hWc.isPreconnected, hzW, e, H, he, hene, hH,
      fun t ht => heH t ⟨ht.1.2, ht.2⟩⟩
  have hCd (j : Fin m) : DifferentiableOn ℂ (fun z => C z j) D' := by
    change DifferentiableOn ℂ (fun z => ∑ i, (A z).adjugate j i * b z i) D'
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hAdj j i).mono inter_subset_left).mul ((htest (x i)).2.2.1.mono inter_subset_right)
  have hGd : DifferentiableOn ℂ G D' :=
    DifferentiableOn.fun_sum fun j _ => (hCd j).smul ((hp (s j)).mono inter_subset_left)
  have hCloc (j : Fin m) : HasLocalDenominators (fun z => C z j) D' U :=
    localDenominators_sum Finset.univ (fun i z => (A z).adjugate j i * b z i) fun i _ =>
      localDenominators_mul hU (hAdj j i) (hloc (x i))
  have hGloc (y : X) : HasLocalDenominators (fun z => L y (G z)) D' U := by
    simp only [G, map_sum, map_smul, smul_eq_mul, mul_comm (C _ _) (L _ _)]
    exact localDenominators_sum Finset.univ (fun j z => L y (p (s j) z) * C z j) fun j _ =>
      localDenominators_mul hU ((L y).differentiable.comp_differentiableOn (hp (s j))) (hCloc j)
  let O := V ∩ d ⁻¹' ({0}ᶜ : Set ℂ)
  have hO : IsOpen O := (hd.continuousOn.mono hVU).isOpen_inter_preimage hV
    isClosed_singleton.isOpen_compl
  obtain ⟨z₀, hz₀, hnz₀⟩ := exists_ne_zero_of_differentiableOn hU hUc hd hne' hV hVU hne
  have hrecover (y : X) (z : P) (hz : z ∈ D') : d z * L y (F z) = L y (G z) := by
    refine eq_of_hasLocalDenominators (Φ₁ := fun t => d t * L y (F t))
      (Φ₂ := fun t => L y (G t)) hU hUc hD' hD' hdD' hdD'
      ((hd.mono inter_subset_left).mul ((htest y).2.2.1.mono inter_subset_right)).continuousOn
      ((L y).differentiable.comp_differentiableOn hGd).continuousOn
      (localDenominators_mul hU hd (hloc y)) (hGloc y) (hVU hz₀) ?_ z hz.1 hz hz
    filter_upwards [hO.mem_nhds (show z₀ ∈ O from ⟨hz₀, hnz₀⟩)] with t ht htD _
    have he := congrArg (L y) (hchamber t ⟨ht.1, htD.2⟩ ht.2)
    simpa only [map_smul, smul_eq_mul] using he
  refine ⟨d, hd, hne', hGd.congr fun z hz => hL (d z • F z) (G z) fun y => ?_⟩
  simpa only [map_smul, smul_eq_mul] using hrecover y z hz

end Langlands.Analysis.Meromorphic
