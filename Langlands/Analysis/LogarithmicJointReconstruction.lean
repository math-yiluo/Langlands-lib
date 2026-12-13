import Langlands.Analysis.LogarithmicCentralFibers
import Langlands.Analysis.HolomorphicPolydiscVectorTaylor

/-! # Joint logarithmic reconstruction at boundary parameters -/

noncomputable section

open Set MvPolynomial
open scoped Classical

namespace Langlands.Analysis

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [TopologicalSpace X]

local notation "Joint" => ι ⊕ κ
local notation "activeTerm[" F "," η "," x "," z "]" =>
  F η x z * Complex.exp (logarithmicExponentEvaluation η (x ∘ Sum.inr))

/-- Assemble the joint family from the interpolants indexed by the central spectrum.
Outside that spectrum the polynomial is zero. -/
def logarithmicJointPolynomialReconstruction (B : Finset (ι → ℂ))
    (q : B → (κ → ℂ) → X → MvPolynomial Joint ℂ)
    (θ : Joint → ℂ) (z : X) : MvPolynomial Joint ℂ :=
  if h : θ ∘ Sum.inl ∈ B then q ⟨θ ∘ Sum.inl, h⟩ (θ ∘ Sum.inr) z else 0

/-- On a compact set of parameters, it suffices to check summability for every
choice of a parameter depending on the index. -/
theorem HasSummableMajorantOn.of_diagonal {I : Type*} {K : Set X}
    {f : I → X → ℂ} (hK : IsCompact K) (hc : ∀ i, ContinuousOn (f i) K)
    (h : ∀ z : I → X, (∀ i, z i ∈ K) → Summable fun i => ‖f i (z i)‖) :
    HasSummableMajorantOn K f := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨_, summable_zero, fun _ _ hp => False.elim hp⟩
  choose z hz hm using fun i => hK.exists_isMaxOn hne (hc i).norm
  exact ⟨_, h z hz, fun i _ hp => hm i hp⟩

/-- Joint logarithmic polynomial terms admit a uniform summable bound over
compact parameter sets for each fixed point below the active thresholds. -/
def HasNormalLogarithmicPolynomialBounds (V : Set X) (r : κ → ℝ)
    (p : (Joint → ℂ) → X → MvPolynomial Joint ℂ) : Prop :=
  ∀ K ⊆ V, IsCompact K → ∀ x, (∀ i, x (Sum.inr i) < r i) →
    HasSummableMajorantOn K (fun θ z => logarithmicPolynomialTerm (p θ z) θ x)

set_option maxHeartbeats 600000 in
/-- A finite reconstruction in the central frequencies extends the joint coefficients
from a dense parameter subset. Absolute convergence holds below the active coordinates
of the interpolation nodes. -/
theorem exists_logarithmicJointReconstructionWithBounds
    (B : Finset (ι → ℂ)) (d : ℕ) (Q : Set (Joint → ℂ))
    (hQ : ∀ θ ∈ Q, θ ∘ Sum.inl ∈ B) {U V : Set X}
    (hUV : U ⊆ V) (hVU : V ⊆ closure U)
    (F : (κ → ℂ) → (Joint → ℝ) → X → ℂ) (s : κ → ℝ) (g : (Joint → ℝ) → X → ℂ)
    (hF : ∀ η x, ContinuousOn (F η x) V)
    (hcover : HasLogarithmicExponentShiftCover {η | ∃ x z, F η x z ≠ 0})
    (habs : ∀ z ∈ V, ∀ x, (∀ i, x (Sum.inr i) < s i) →
      Summable (fun η => ‖activeTerm[F, η, x, z]‖) ∧
      HasSum (fun η => activeTerm[F, η, x, z]) (g x z))
    (p₀ : U → (Joint → ℂ) → MvPolynomial Joint ℂ)
    (hdeg : ∀ z θ, (p₀ z θ).totalDegree ≤ d)
    (hsupp : ∀ z, {θ | p₀ z θ ≠ 0} ⊆ Q)
    (hrep : ∀ z : U, ∀ η x,
      F η x z.val = ∑ c ∈ B, logarithmicPolynomialTerm (p₀ z (Sum.elim c η)) (Sum.elim c 0) x) :
    ∃ (r : κ → ℝ) (p : (Joint → ℂ) → X → MvPolynomial Joint ℂ),
      (∀ i, r i ≤ s i) ∧ (∀ θ z, (p θ z).totalDegree ≤ d) ∧
      (∀ z ∈ V, {θ | p θ z ≠ 0} ⊆ Q) ∧ (∀ z : U, ∀ θ, p θ z.val = p₀ z θ) ∧
      (∀ z ∈ V, ∀ x, (∀ i, x (Sum.inr i) < r i) →
        Summable (fun θ => ‖logarithmicPolynomialTerm (p θ z) θ x‖) ∧
        HasSum (fun θ => logarithmicPolynomialTerm (p θ z) θ x) (g x z)) ∧
      ((∀ K ⊆ V, IsCompact K → ∀ x : Joint → ℝ, (∀ i, x (Sum.inr i) < s i) →
        HasSummableMajorantOn K (fun η z => activeTerm[F, η, x, z])) →
          HasNormalLogarithmicPolynomialBounds V r p) := by
  let c (j : B) : Joint → ℂ := Sum.elim j.val 0
  have hc : Function.Injective c := fun j l h =>
    Subtype.ext (funext fun i => congrFun h (Sum.inl i))
  obtain ⟨n, a, b, ha, hb, hinterp⟩ :=
    exists_logarithmicPolynomialInterpolation c hc d (Sum.elim 0 s)
  let q (j : B) (η : κ → ℂ) (z : X) := logarithmicPolynomialReconstruction a b (F η) j z
  have hq (j : B) (η : κ → ℂ) (z : U) : q j η z.val = p₀ z (Sum.elim j.val η) := by
    rw [hinterp (fun l => p₀ z (Sum.elim l.val η)) (fun l => hdeg z _) j]
    unfold q logarithmicPolynomialReconstruction
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    rw [hrep]
    exact (Finset.sum_coe_sort B
      (fun l => logarithmicPolynomialTerm (p₀ z (Sum.elim l η)) (Sum.elim l 0) (a t))).symm
  let p := logarithmicJointPolynomialReconstruction B q
  have hp (j : B) (η : κ → ℂ) (z : X) : p (Sum.elim j.val η) z = q j η z := by
    simp only [p, logarithmicJointPolynomialReconstruction, Sum.elim_comp_inl, Sum.elim_comp_inr, j.property, dite_true, Subtype.coe_eta]
  have he (z : U) (θ : Joint → ℂ) : p θ z.val = p₀ z θ := by
    by_cases h : θ ∘ Sum.inl ∈ B
    · have hsplit : Sum.elim (θ ∘ Sum.inl) (θ ∘ Sum.inr) = θ := by
        funext i; cases i <;> rfl
      simpa only [p, logarithmicJointPolynomialReconstruction, h, dite_true, hsplit] using hq ⟨θ ∘ Sum.inl, h⟩ (θ ∘ Sum.inr) z
    · have hz : p₀ z θ = 0 := by
        by_contra hn
        exact h (hQ θ (hsupp z hn))
      simp only [p, logarithmicJointPolynomialReconstruction, h, dite_false, hz]
  have hqc (j : B) (η : κ → ℂ) (w : Joint → ℂ) : ContinuousOn (fun z => eval w (q j η z)) V := by
    simp only [q, logarithmicPolynomialReconstruction, smul_eq_C_mul, map_sum, map_mul, eval_C]
    exact continuousOn_finsetSum _ fun t _ => (hF η (a t)).mul continuousOn_const
  have hpc (θ : Joint → ℂ) (w : Joint → ℂ) : ContinuousOn (fun z => eval w (p θ z)) V := by
    by_cases h : θ ∘ Sum.inl ∈ B
    · simpa only [p, logarithmicJointPolynomialReconstruction, h, dite_true] using hqc ⟨θ ∘ Sum.inl, h⟩ (θ ∘ Sum.inr) w
    · simp only [p, logarithmicJointPolynomialReconstruction, h, dite_false, map_zero]
      exact continuousOn_const
  have hpdeg (θ : Joint → ℂ) (z : X) : (p θ z).totalDegree ≤ d := by
    by_cases h : θ ∘ Sum.inl ∈ B
    · simp only [p, logarithmicJointPolynomialReconstruction, h, dite_true, q]
      exact totalDegree_logarithmicPolynomialReconstruction_le _ _ _ d hb _ _
    · simp [p, logarithmicJointPolynomialReconstruction, h]
  have hpsupp (z : X) (hz : z ∈ V) : {θ | p θ z ≠ 0} ⊆ Q := by
    intro θ hθ
    by_contra hn
    apply hθ
    apply mvPolynomial_eq_of_eval_eq_on_open isOpen_univ (Set.univ_nonempty (α := Joint → ℝ))
    intro x _
    let w : Joint → ℂ := fun i => (x i : ℂ)
    have hzero : EqOn (fun y => eval w (p θ y)) 0 U := by
      intro y hy
      change eval w (p θ y) = 0
      rw [he ⟨y, hy⟩ θ, show p₀ ⟨y, hy⟩ θ = 0 from by
        by_contra hne
        exact hn (hsupp ⟨y, hy⟩ hne), map_zero]
    exact hzero.of_subset_closure (hpc θ w) continuousOn_const hUV hVU hz
  have hqrep (η : κ → ℂ) (x : Joint → ℝ) :
      EqOn (F η x) (fun z => ∑ j : B, logarithmicPolynomialTerm (q j η z) (c j) x) V := by
    have h₀ : EqOn (F η x) (fun z => ∑ j : B, logarithmicPolynomialTerm (q j η z) (c j) x) U := by
      intro z hz
      simp_rw [hq _ _ ⟨z, hz⟩]
      rw [hrep ⟨z, hz⟩ η x]
      exact (Finset.sum_coe_sort B
        (fun l => logarithmicPolynomialTerm (p₀ ⟨z, hz⟩ (Sum.elim l η)) (Sum.elim l 0) x)).symm
    refine h₀.of_subset_closure (hF η x) ?_ hUV hVU
    apply continuousOn_finsetSum
    intro j _
    exact (hqc j η _).mul continuousOn_const
  have hbdd (i : κ) : BddBelow (insert (s i) (range (fun t : Fin n => a t (Sum.inr i)))) :=
    ((finite_range _).insert _).bddBelow
  choose r hr using hbdd
  have hrs (i : κ) : r i ≤ s i := hr i (mem_insert _ _)
  let weight (l : (κ → ℂ) × B) : Joint → ℂ := Sum.elim l.2.val l.1
  have hinj : Function.Injective weight := by
    intro l l' h
    exact Prod.ext (funext fun i => congrFun h (Sum.inr i))
      (Subtype.ext (funext fun i => congrFun h (Sum.inl i)))
  have hout (θ : Joint → ℂ) (hθ : θ ∉ range weight) (z : X) : p θ z = 0 := by
    have h : θ ∘ Sum.inl ∉ B := by
      intro hB
      apply hθ
      refine ⟨(θ ∘ Sum.inr, ⟨θ ∘ Sum.inl, hB⟩), funext fun i => ?_⟩
      cases i <;> rfl
    simp [p, logarithmicJointPolynomialReconstruction, h]
  refine ⟨r, p, hrs, hpdeg, hpsupp, he, ?_, ?_⟩
  swap
  · intro hmaj K hK hcompact x hx
    apply HasSummableMajorantOn.of_diagonal hcompact
    · intro θ
      exact ((hpc θ (fun i => (x i : ℂ))).mono hK).mul_const _
    intro z hz
    let T (θ : Joint → ℂ) := logarithmicPolynomialTerm (p θ (z θ)) θ x
    have hzero (θ : Joint → ℂ) (hθ : θ ∉ range weight) : ‖T θ‖ = 0 := by
      simp [T, hout θ hθ, logarithmicPolynomialTerm]
    have hbound (t : Fin n) (i : κ) : x (Sum.inr i) ≤ a t (Sum.inr i) :=
      (hx i).le.trans (hr i (mem_insert_of_mem _ (mem_range_self t)))
    have hnorm : Summable (fun l : B × (κ → ℂ) => ‖T (weight l.swap)‖) := by
      refine (summable_prod_of_nonneg fun _ => norm_nonneg _).2
        ⟨fun j => ?_, (hasSum_fintype _).summable⟩
      let G (η : κ → ℂ) (v : Joint → ℝ) (_ : Unit) := F η v (z (weight (η, j)))
      have hab (t : Fin n) : Summable fun η => ‖activeTerm[G, η, a t, ()]‖ := by
        obtain ⟨u, hu, hbound'⟩ := hmaj K hK hcompact (a t) (fun i => ha t (Sum.inr i))
        exact hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun η => hbound' η _ (hz _))
      have hcov : HasLogarithmicExponentShiftCover {η | ∃ t, G η (a t) () ≠ 0} := by
        apply hcover.mono
        rintro η ⟨t, ht⟩
        exact ⟨a t, z (weight (η, j)), ht⟩
      have hs := summable_norm_logarithmicPolynomialReconstruction (fun j : B => j.val)
        a b G () hcov hab x hbound
      simp only [T, Prod.swap_prod_mk, weight, hp]
      have hsj := hs.comp_injective (show Function.Injective (fun η : κ → ℂ => (j, η)) from
        fun _ _ e => congrArg Prod.snd e)
      simpa only [Function.comp_def, q, G, weight, logarithmicPolynomialReconstruction] using hsj
    exact ((hinj.hasSum_iff (f := fun θ => ‖T θ‖) hzero).mp hnorm.prod_symm.hasSum).summable
  intro z hz x hx
  have hbound (t : Fin n) (i : κ) : x (Sum.inr i) ≤ a t (Sum.inr i) :=
    (hx i).le.trans (hr i (mem_insert_of_mem _ (mem_range_self t)))
  have hab (t : Fin n) : Summable (fun η => ‖activeTerm[F, η, a t, z]‖) :=
    (habs z hz (a t) (fun i => ha t (Sum.inr i))).1
  let term (θ : Joint → ℂ) := logarithmicPolynomialTerm (p θ z) θ x
  have hterm (θ : Joint → ℂ) (hθ : θ ∉ range weight) : term θ = 0 := by
    simp [term, hout θ hθ, logarithmicPolynomialTerm]
  have hnorm : Summable (fun l => ‖term (weight l)‖) := by
    simp only [term, weight, hp]
    exact (summable_norm_logarithmicPolynomialReconstruction (fun j : B => j.val) a b F z
      (hcover.mono (by rintro η ⟨t, ht⟩; exact ⟨a t, z, ht⟩)) hab x hbound).prod_symm
  have hfiber (η : κ → ℂ) : HasSum (fun j => term (weight (η, j))) (activeTerm[F, η, x, z]) := by
    convert hasSum_fintype (fun j : B => term (weight (η, j))) using 1
    simp only [term, weight, hp, logarithmicPolynomialTerm_sumElim _ _ η x, ← Finset.sum_mul]
    rw [show (∑ j : B, logarithmicPolynomialTerm (q j η z) (Sum.elim j.val 0) x) = F η x z
      from (hqrep η x hz).symm]
  have hnormzero (θ : Joint → ℂ) (hθ : θ ∉ range weight) : ‖term θ‖ = 0 := by
    rw [hterm θ hθ, norm_zero]
  refine ⟨((hinj.hasSum_iff (f := fun θ => ‖term θ‖) hnormzero).mp hnorm.hasSum).summable, ?_⟩
  have htotal := hnorm.of_norm.hasSum
  have hvalue : (∑' l, term (weight l)) = g x z := (htotal.prod_fiberwise hfiber).unique
    (habs z hz x (fun i => (hx i).trans_le (hrs i))).2
  exact (hinj.hasSum_iff (f := term) hterm).mp (hvalue ▸ htotal)

set_option maxHeartbeats 600000 in
/-- A finite reconstruction in the central frequencies extends the joint coefficients
from a dense parameter subset. Absolute convergence holds below the active coordinates
of the interpolation nodes. -/
theorem exists_logarithmicJointReconstruction
    (B : Finset (ι → ℂ)) (d : ℕ) (Q : Set (Joint → ℂ))
    (hQ : ∀ θ ∈ Q, θ ∘ Sum.inl ∈ B) {U V : Set X}
    (hUV : U ⊆ V) (hVU : V ⊆ closure U)
    (F : (κ → ℂ) → (Joint → ℝ) → X → ℂ) (s : κ → ℝ) (g : (Joint → ℝ) → X → ℂ)
    (hF : ∀ η x, ContinuousOn (F η x) V)
    (hcover : HasLogarithmicExponentShiftCover {η | ∃ x z, F η x z ≠ 0})
    (habs : ∀ z ∈ V, ∀ x, (∀ i, x (Sum.inr i) < s i) →
      Summable (fun η => ‖activeTerm[F, η, x, z]‖) ∧
      HasSum (fun η => activeTerm[F, η, x, z]) (g x z))
    (p₀ : U → (Joint → ℂ) → MvPolynomial Joint ℂ)
    (hdeg : ∀ z θ, (p₀ z θ).totalDegree ≤ d)
    (hsupp : ∀ z, {θ | p₀ z θ ≠ 0} ⊆ Q)
    (hrep : ∀ z : U, ∀ η x,
      F η x z.val = ∑ c ∈ B, logarithmicPolynomialTerm (p₀ z (Sum.elim c η)) (Sum.elim c 0) x) :
    ∃ (r : κ → ℝ) (p : (Joint → ℂ) → X → MvPolynomial Joint ℂ),
      (∀ i, r i ≤ s i) ∧ (∀ θ z, (p θ z).totalDegree ≤ d) ∧
      (∀ z ∈ V, {θ | p θ z ≠ 0} ⊆ Q) ∧ (∀ z : U, ∀ θ, p θ z.val = p₀ z θ) ∧
      ∀ z ∈ V, ∀ x, (∀ i, x (Sum.inr i) < r i) →
        Summable (fun θ => ‖logarithmicPolynomialTerm (p θ z) θ x‖) ∧
        HasSum (fun θ => logarithmicPolynomialTerm (p θ z) θ x) (g x z) := by
  obtain ⟨r, p, hr, hp, hs, he, hsum, _⟩ := exists_logarithmicJointReconstructionWithBounds
    B d Q hQ hUV hVU F s g hF hcover habs p₀ hdeg hsupp hrep
  exact ⟨r, p, hr, hp, hs, he, hsum⟩

end Langlands.Analysis
