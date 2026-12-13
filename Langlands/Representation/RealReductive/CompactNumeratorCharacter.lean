import Langlands.Representation.RealReductive.CompactNumeratorCasimir
import Langlands.Algebra.HarishChandra.HighestWeightNegativeWords
import Mathlib.Algebra.MonoidAlgebra.Lift

/-! # The finite compact character and its dominant numerator coefficients -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup
open FormalCharacter AddMonoidAlgebra Langlands.Algebra.HarishChandra Langlands.Archimedean
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  (ht : R.IsCompactCartan 𝔱) {V : Type w} [AddCommGroup V] [Module ℂ V]
  {d : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} {σ : Representation ℂ R.maximalCompact V}

local notation "W" => (𝔱 →ₗ[ℝ] ℂ)
local notation "K" => R.kAlgebra
local notation "L" => R.complexLieAlgebra
local notation "E" => R.compactCartanKWeightSpace ht d
local notation "H" => R.compactCartanKHighestWeightSpace ht Δ d
local notation "C" => R.compactPositiveRoots Δ
local notation "P" => R.compactCartanWeightPairing 𝔱 ht
local notation "r" => rho C

open private exists_reflection_weyl_forms from
  Langlands.Representation.RealReductive.CompactCartanWeylDifference

/-- A representative of the reflection maps each occurring weight space injectively
into the reflected one. Applying the same inequality twice gives equality. -/
theorem finrank_compactCartanKWeightSpace_reflect [ConnectedSpace G] [FiniteDimensional ℂ V]
    (hσ : R.IsKTypeDifferential σ d) {α : W} (ha : R.IsCompactRoot 𝔱 α) (ν : W) :
    Module.finrank ℂ (E (R.compactCartanReflectWeight α ν)) = Module.finrank ℂ (E ν) := by
  let s := R.compactCartanReflectWeight α
  have hle (μ : W) : Module.finrank ℂ (E μ) ≤ Module.finrank ℂ (E (s μ)) := by
    by_cases hz : E μ = ⊥
    · rw [hz, finrank_bot]; exact Nat.zero_le _
    have him := R.re_eq_zero_of_isAnalyticallyIntegral ht (hσ.isAnalyticallyIntegral_of_weight ht hz)
    obtain ⟨n, hn⟩ := exists_reflection_weyl_forms R ht ha him
    let k : R.maximalCompact := ⟨n, R.mem_maximalCompact_of_compactCartan_normalizer ht n.property⟩
    let he := R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht n
    let e := R.cartanConjLieEquiv he
    let t (X : 𝔱) : K := R.complexCartanInKEquiv ht (R.complexCartanOne X)
    have had (X : 𝔱) : R.harishChandraPair.kAdLieHom k (t X) = t (e X) := by
      apply Subtype.ext
      change R.pairAdjoint k ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) =
        (1 : ℂ) ⊗ₜ[ℝ] (e X : R.lieAlgebra)
      rw [R.pairAdjoint_tmul, show (e X : R.lieAlgebra) = R.adjoint (n : G) X from
        R.coe_cartanConjLieEquiv he X]
      rfl
    have hmap (x : V) (hx : x ∈ E μ) : σ k x ∈ E (s μ) := by
      rw [show s μ = R.cartanConjForms he μ from hn.symm, R.mem_compactCartanKWeightSpace ht]
      intro Y
      obtain ⟨X, rfl⟩ := e.surjective Y
      change d (t (e X)) (σ k x) = R.cartanConjForms he μ (e X) • σ k x
      rw [← had]
      refine (hσ.map_apply_conj k (t X) x).symm.trans ?_
      change σ k (d (R.complexCartanInKEquiv ht (R.complexCartanOne X)) x) = R.cartanConjForms he μ (R.cartanConjLieEquiv he X) • σ k x
      rw [R.cartanConjForms_apply_cartanConjLieEquiv,
        (R.mem_compactCartanKWeightSpace ht).mp hx X, map_smul]
    refine LinearMap.finrank_le_finrank_of_injective (f := (σ k).restrict hmap) ?_
    intro x y heq
    have h := congrArg (fun z : E (s μ) => σ k⁻¹ (z : V)) heq
    change σ k⁻¹ (σ k x) = σ k⁻¹ (σ k y) at h
    apply Subtype.ext
    simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] using h
  have h := hle (s ν)
  rw [show s (s ν) = ν from R.compactCartanReflectWeight_involutive ht ha.1 ν] at h
  exact le_antisymm h (hle ν)

variable (hd : R.IsPositiveSystem 𝔱 Δ) {I : Type*} [Fintype I] (b : Module.Basis I ℂ V)
  (wt : I → 𝔱 →ₗ[ℝ] ℂ) (hb : ∀ i, b i ∈ R.compactCartanKWeightSpace ht d (wt i))
local notation "S" => R.compactPositiveRootsFinset ht hd
local notation "D" => (denom S * charSum wt)
include hb

include hd in
/-- Evaluate the formal product on the Cartan algebra, including its singular set. -/
theorem compactNumerator_trace (hσ : R.IsKTypeDifferential σ d) (X : 𝔱)
    (k : R.maximalCompact) (hk : (k : G) = R.exp (X : R.lieAlgebra)) :
    LinearMap.trace ℂ V (σ k) * ∏ᶠ α ∈ C, (1 - Complex.exp (-α X)) =
      ∑ᶠ ν, (D).coeff ν * Complex.exp (ν X) := by
  classical
  let g : Multiplicative W →* ℂ :=
    { toFun := fun μ => Complex.exp (μ.toAdd X)
      map_one' := by simp
      map_mul' := by intro μ ν; simp [Complex.exp_add] }
  let ev : AddMonoidAlgebra ℂ W →+* ℂ := liftNCRingHom (RingHom.id ℂ) g (fun _ _ => mul_comm _ _)
  have he (ν : W) (c : ℂ) : ev (single ν c) = c * Complex.exp (ν X) :=
    liftNCRingHom_single _ _ _ _ _
  have hsum (f : AddMonoidAlgebra ℂ W) : (∑ᶠ ν, f.coeff ν * Complex.exp (ν X)) = ev f := by
    rw [finsum_eq_sum_of_support_subset _ (s := f.coeff.support) (by
      intro ν hν
      exact Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul (Function.mem_support.mp hν)))]
    conv_rhs => rw [← f.sum_coeff_single, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun ν _ => (he ν _).symm
  have htr : ev (charSum wt) = LinearMap.trace ℂ V (σ k) := by
    rw [charSum, map_sum, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he, one_mul, Matrix.diag_apply, LinearMap.toMatrix_apply, hσ.exp_apply_of_mem_weight ht (hb i) X k hk]
    simp
  have hC : C = (S : Set W) := Set.ext fun _ => (R.mem_compactPositiveRootsFinset ht hd).symm
  rw [hsum, map_mul, htr, mul_comm, hC, finprod_mem_coe_finset, denom, map_prod]
  simp only [map_sub, map_one, he, one_mul, LinearMap.neg_apply]

include hd in
/-- A nonzero highest vector bounds all weights for every functional positive on
compact positive roots. Use ordered PBW with the grading of the chosen chamber. -/
private theorem compactNumerator_upper (hi : IsIrreducibleLieRepresentation d)
    (p : W →ₗ[ℝ] ℝ) (hp : ∀ α ∈ S, 0 < p α) {ν : W} (hne : H ν ≠ ⊥) :
    ∀ μ, (charSum wt).coeff μ ≠ 0 → p μ ≤ p ν := by
  classical
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
  have hcyc : cyclicLieSubmodule d x = ⊤ :=
    (hi.2 _ (fun Y _ hy => cyclicLieSubmodule_stable d x Y hy)).resolve_left
      ((Submodule.ne_bot_iff _).mpr ⟨x, mem_cyclicLieSubmodule d x, hx0⟩)
  obtain ⟨X₀, hreg, he⟩ := id hd
  let e := R.complexCartanInKEquiv ht
  let X := -Complex.I • R.complexCartanOne X₀
  obtain ⟨B, β, hform, hroot, hpos, _⟩ := R.exists_sortedWeightBasis_kAlgebra ht X₀ hreg he
  obtain ⟨hxw, hxk⟩ := (R.mem_compactCartanKHighestWeightSpace ht).mp hx
  let a := B.b.reindex Fin.revPerm
  let grade (i : Fin B.n) := realWeight B.w (e X) i.rev
  have ha (i : Fin B.n) : a i = B.b i.rev := by simp [a, Fin.revPerm]
  have hneg (i : Fin B.n) (hi : grade i < 0) : p (β i.rev) ≤ 0 := by
    change (B.w i.rev (e X)).re < 0 at hi
    rw [hform, R.complexCartanForm_grade_re] at hi
    have hn : β i.rev ≠ 0 := by intro h; simp [h] at hi
    have hc := (R.isCompactRoot_iff_mem_kAlgebra_of_rootVector ht hn (hroot i.rev)
      (fun h => B.b.ne_zero i.rev (Subtype.ext h))).mpr (B.b i.rev).property
    have hm := (R.isCompactRoot_neg_iff ht _).mpr hc
    have h := hp (-β i.rev) ((R.mem_compactPositiveRootsFinset ht hd).mpr
      ⟨by rw [he]; exact ⟨hm.1, by simpa using hi⟩, hm⟩)
    exact (neg_pos.mp (by rwa [← map_neg])).le
  have hmono : Monotone grade := fun _ _ hij => B.antitone (Fin.rev_le_rev.mpr hij)
  have hline (i : Fin B.n) (hg : 0 ≤ grade i) : d (a i) x ∈ ℂ ∙ x := by
    rw [ha]
    rcases hg.eq_or_lt with hg | hg
    · obtain ⟨Y, hY⟩ := e.surjective ⟨B.b i.rev, (B.zero _ hg.symm).1⟩
      rw [← show (e Y : K) = B.b i.rev from congrArg Subtype.val hY, hxw]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
    · rw [hxk _ ((hpos i.rev).mp hg) _ (hroot i.rev)]
      exact Submodule.zero_mem _
  have hword (l : List (Fin B.n)) (hl : ∀ i ∈ l, grade i < 0) :
      ∃ τ : W, p τ ≤ p ν ∧ basisWordVector a d x l ∈ E τ := by
    induction l with
    | nil => exact ⟨ν, le_rfl, by rw [basisWordVector_nil]; exact (R.mem_compactCartanKWeightSpace_iff_complex ht).mpr hxw⟩
    | cons i l ih =>
      obtain ⟨τ, hτ, hy⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      refine ⟨τ + β i.rev, ?_, ?_⟩
      · rw [map_add]
        exact (add_le_of_nonpos_right (hneg i (hl i (List.mem_cons_self ..)))).trans hτ
      rw [basisWordVector_cons, ha]
      simpa only [one_smul, pow_one] using R.pow_mem_compactCartanKWeightSpace ht d (hroot i.rev) hy 1
  intro μ hμ
  by_contra! hlt
  have hzero (i : I) (hi : wt i = μ) : ⊤ ≤ LinearMap.ker (b.coord i) := by
    rw [← hcyc, cyclicLieSubmodule_eq_span_negativeWords a d x grade hmono hline]
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    obtain ⟨τ, hτ, hy⟩ := hword l.1 l.2
    exact R.compactNumerator_coord ht b wt hb hy (i := i) (fun h =>
      hlt.not_ge (by rwa [← hi, h]))
  apply hμ
  rw [charSum, coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hn : wt i ≠ μ := by
    intro hi
    have h : b.coord i (b i) = 0 := hzero i hi Submodule.mem_top
    simp [Module.Basis.coord_apply] at h
  simp [hn]

/-- The numerator coefficient at a dominant integral weight counts highest vectors. -/
theorem compactNumerator_dominant [ConnectedSpace G] [FiniteDimensional ℂ V]
    (hσ : R.IsKTypeDifferential σ d) (hi : IsIrreducibleLieRepresentation d)
    {ν : W} (hν : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν) :
    (D).coeff ν = (Module.finrank ℂ (H ν) : ℂ) := by
  classical
  let p := P (ν + r)
  have hp : ∀ α ∈ S, 0 < p α := R.compactNumerator_positive ht hd hν.1
  have hmem (μ : W) : (charSum wt).coeff μ ≠ 0 ↔ E μ ≠ ⊥ := by
    rw [R.compactNumerator_coeff ht b wt hb, Ne, Ne, Nat.cast_eq_zero, Submodule.finrank_eq_zero]
  by_cases hu : ∀ μ, (charSum wt).coeff μ ≠ 0 → p μ ≤ p ν
  · have he : H ν = E ν := by
      ext x
      rw [R.mem_compactCartanKHighestWeightSpace ht, R.mem_compactCartanKWeightSpace_iff_complex ht]
      refine ⟨And.left, fun hx => ⟨hx, ?_⟩⟩
      intro α ha Y hY
      have hy : d Y x ∈ E (ν + α) := by
        simpa only [one_smul, pow_one] using R.pow_mem_compactCartanKWeightSpace ht d hY
          ((R.mem_compactCartanKWeightSpace_iff_complex ht).mpr hx) 1
      by_contra hn
      have h := hu (ν + α) ((hmem _).mpr ((Submodule.ne_bot_iff _).mpr ⟨_, hy, hn⟩))
      rw [map_add] at h
      exact (lt_add_of_pos_right _ (hp α ((R.mem_compactPositiveRootsFinset ht hd).mpr ha))).not_ge h
    rw [coeff_of_upper S _ p.toAddMonoidHom hp ν hu, R.compactNumerator_coeff ht b wt hb, he]
  · have hz : H ν = ⊥ := by
      by_contra hn
      exact hu (R.compactNumerator_upper ht hd b wt hb hi p hp hn)
    rw [hz, finrank_bot, Nat.cast_zero]
    by_contra hn
    push Not at hu
    obtain ⟨τ, hτ, hlt⟩ := hu
    obtain ⟨μ, hm, hmax⟩ := (charSum wt).coeff.support.exists_max_image p
      ⟨τ, Finsupp.mem_support_iff.mpr hτ⟩
    have hμ := Finsupp.mem_support_iff.mp hm
    have hlt' := hlt.trans_le (hmax τ (Finsupp.mem_support_iff.mpr hτ))
    have hne : (D).coeff μ ≠ 0 := by
      rw [coeff_of_upper S _ p.toAddMonoidHom hp μ (fun _ h => hmax _ (Finsupp.mem_support_iff.mpr h))]
      exact hμ
    have him (i : I) := R.re_eq_zero_of_isAnalyticallyIntegral ht
      (hσ.isAnalyticallyIntegral_of_weight ht ((Submodule.ne_bot_iff _).mpr ⟨b i, hb i, b.ne_zero i⟩))
    exact (R.compactNumerator_norm_lt ht hν.2 (hσ.isAnalyticallyIntegral_of_weight ht
      ((hmem μ).mp hμ)) (fun he => hlt'.ne (congrArg p he)) hlt'.le).ne
      (R.compactNumerator_norm_eq ht hd b wt hb hi him hn hne)

end Langlands.RealReductive.RealReductiveGroup
