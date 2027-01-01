import Langlands.Stabilization.Local.WeightedPadic.ReturnBounds
import Langlands.Stabilization.Local.WeightedPadic.LevelTestsProof

/-! # Bounds on both operators from the common return eigenvalue -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Topology Metric
open scoped CategoryTheory.MonObj ComplexConjugate

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v

namespace ReturnBounds

variable {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]

/-- A separating family of upper estimates gives an operator bound by
compactness of the unit sphere of the target. -/
private theorem bound_of_tests {Idx : Type*} (J : Idx → H →L[ℂ] K) (b : Idx → ℝ)
    (hb : ∀ i, 0 ≤ b i)
    (ht : ∀ y : K, y ≠ 0 → ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℂ W)
      (g : K →L[ℂ] W) (C : ℝ), g y ≠ 0 ∧ 0 ≤ C ∧ ∀ i x, ‖g (J i x)‖^2 ≤ C * b i * ‖x‖^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖J i‖^2 ≤ C * b i := by
  let := FiniteDimensional.proper ℂ K
  let P (U : Set K) := ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ (i : Idx) (x : H) (r : ℂ),
    J i x = r • z → ‖r‖^2 ≤ C * b i * ‖x‖^2
  have hs : P (sphere (0 : K) 1) := by
    apply (isCompact_sphere (0 : K) 1).induction_on (p := P)
    · exact ⟨0,le_rfl,fun _ h => False.elim h⟩
    · rintro U V huv ⟨C,hC,h⟩
      exact ⟨C,hC,fun z hz => h z (huv hz)⟩
    · rintro U V ⟨C,hC,hU⟩ ⟨D,_,hV⟩
      refine ⟨max C D,hC.trans (le_max_left _ _),fun z hz i x r he => ?_⟩
      rcases hz with hz | hz
      · exact (hU z hz i x r he).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hb i)) (sq_nonneg _))
      · exact (hV z hz i x r he).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (hb i)) (sq_nonneg _))
    · intro y hy
      have hy' : y ≠ 0 := by rintro rfl; simp at hy
      obtain ⟨W,_,_,g,C,hg,hC,h⟩ := ht y hy'
      have hp := sq_pos_of_pos (norm_pos_iff.mpr hg)
      obtain ⟨a,ha,ha'⟩ := exists_between hp
      refine ⟨{z | a < ‖g z‖^2},mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const (g.continuous.norm.pow 2)).mem_nhds ha'),
        C / a,div_nonneg hC ha.le,fun z hz i x r he => ?_⟩
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ha]
      have hh := h i x
      rw [he,map_smul,norm_smul,mul_pow] at hh
      exact (mul_le_mul_of_nonneg_left (le_of_lt hz) (sq_nonneg _)).trans hh
  obtain ⟨C,hC,h⟩ := hs
  refine ⟨C,hC,fun i => (Real.le_sqrt (norm_nonneg _) (mul_nonneg hC (hb i))).mp ?_⟩
  apply (J i).opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow,Real.sq_sqrt (mul_nonneg hC (hb i))]
  by_cases hz : J i x = 0
  · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg hC (hb i)) (sq_nonneg _)
  have hh := h ((‖J i x‖⁻¹ : ℂ) • J i x)
    (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hz)) i x (‖J i x‖ : ℂ)
    (smul_inv_smul₀ (by simp [hz] : (‖J i x‖ : ℂ) ≠ 0) _).symm
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_norm] using hh

private theorem inner_eigen {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {x : V} {y : W} {k b : ℂ} (h : inner ℂ (b • x) x = k * inner ℂ y y) :
    b * (‖x‖ : ℂ)^2 = conj k * (‖y‖ : ℂ)^2 ∧ ‖b‖ * ‖x‖^2 = ‖k‖ * ‖y‖^2 := by
  rw [inner_smul_left,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  change conj b * (‖x‖ : ℂ)^2 = k * (‖y‖ : ℂ)^2 at h
  constructor
  · simpa only [map_mul,map_pow,Complex.conj_ofReal,starRingEnd_self_apply] using congrArg (conj : ℂ → ℂ) h
  · simpa only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_norm,Complex.norm_conj]
      using congrArg norm h

private theorem phase_lower {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {x : V} {y : W} {k b : ℂ} {C : ℝ} (hx : x ≠ 0) (hk : k ≠ 0)
    (h : inner ℂ (b • x) x = k * inner ℂ y y) (hle : ‖x‖ ≤ C * ‖y‖) :
    b = (conj k / (‖k‖ : ℂ)) * (‖b‖ : ℂ) ∧ 1 ≤ C^2 / ‖k‖ * ‖b‖ := by
  obtain ⟨he,hn⟩ := inner_eigen h
  constructor
  · have he' : (‖b‖ : ℂ) * (‖x‖ : ℂ)^2 = (‖k‖ : ℂ) * (‖y‖ : ℂ)^2 := by exact_mod_cast hn
    apply mul_right_cancel₀ (by simp [hx] : (‖x‖ : ℂ)^2 ≠ 0)
    rw [he,mul_assoc _ (‖b‖ : ℂ),he',← mul_assoc,div_mul_cancel₀ _ (by simp [hk])]
  · have hs := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow] at hs
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hx))
    rw [one_mul,mul_assoc _ ‖b‖,hn,← mul_assoc,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hk)]
    exact hs

variable [FiniteDimensional ℂ H]
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L Q : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {e : Weighted.HeightImage M.α ≃+ Λ} {τ : TemperedOmega.{u} M}
  {N : OpenSubgroup (rationalPoints X.G)} {S : Set (RealTorus Λ)}
  {i : H →ₗ[ℂ] sections L e τ 0} {j : K →ₗ[ℂ] sections Q e τ 0}
  {J : RealTorus Λ → H →L[ℂ] K} {O : RealTorus Λ → K →L[ℂ] H}

private theorem forward (hL : CommonLevi L Q) (hn : N.toSubgroup ≤ L.L.chart.K)
    (hj : IsStandardFamily L Q e τ N S i j J) (ho : IsStandardFamily Q L e τ N S j i O)
    (T : H →L[ℂ] H) (b : RealTorus Λ → ℂ)
    (he : ∀ s ∈ S, (O s).comp (J s) * T = b s • T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ S, ‖(J s).comp T‖^2 ≤ C * ‖b s‖ := by
  suffices hh : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : S, ‖(J s.val).comp T‖^2 ≤ C * ‖b s.val‖ by
    obtain ⟨C,hC,h⟩ := hh
    exact ⟨C,hC,fun s hs => h ⟨s,hs⟩⟩
  refine bound_of_tests.{u} (fun s : S => (J s.val).comp T) (fun s => ‖b s.val‖) (fun _ => norm_nonneg _) ?_
  intro y hy
  obtain ⟨V,W,_,_,_,_,f,g,k,_,hfg,hk,h⟩ := levelTests hL hn hj ho 0 y (Or.inr hy)
  let A := f.toContinuousLinearMap.comp T
  refine ⟨W,_,_,g.toContinuousLinearMap,‖A‖^2 / ‖k‖,
    hfg.resolve_left (by simp),by positivity,fun s x => ?_⟩
  have h₁ := (h s.val s.prop).1 (T x) (J s.val (T x))
  have h₂ : O s.val (J s.val (T x)) = b s.val • T x := DFunLike.congr_fun (he s.val s.prop) x
  rw [h₂,map_smul] at h₁
  have h₃ := (inner_eigen h₁).2
  change ‖g (J s.val (T x))‖^2 ≤ _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (norm_pos_iff.mpr hk),mul_comm _ ‖k‖,← h₃]
  calc
    _ ≤ ‖b s.val‖ * (‖A‖ * ‖x‖)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm x) 2) (norm_nonneg _)
    _ = _ := by ring

private theorem reverse_bound (hL : CommonLevi L Q) (hn : N.toSubgroup ≤ L.L.chart.K)
    (hj : IsStandardFamily L Q e τ N S i j J) (ho : IsStandardFamily Q L e τ N S j i O)
    (T : H →L[ℂ] H) (b : RealTorus Λ → ℂ)
    (hc : ∀ s ∈ S, ∀ t ∈ S, Commute T ((O s).comp (J t)))
    (he : ∀ s ∈ S, (O s).comp (J s) * T = b s • T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ S, ‖T.comp (O s)‖^2 ≤ C * ‖b s‖ := by
  by_cases hne : S.Nonempty
  · obtain ⟨t,ht⟩ := hne
    have hi : (J t).IsInvertible := by
      obtain ⟨_,A,_,hr,hv⟩ := hj.2.2
      rw [hv t ht]
      exact (hr ht).2
    let Z := (J t).comp (T.comp (J t).inverse)
    have hz (s) (hs : s ∈ S) (y : K) : O s (Z y) = T (O s y) := by
      have hw : J t ((J t).inverse y) = y := (hi.inverse_apply_eq.mp rfl).symm
      have hh : O s (Z y) = T (O s (J t ((J t).inverse y))) :=
        DFunLike.congr_fun (hc s hs t ht).eq.symm ((J t).inverse y)
      rwa [hw] at hh
    have he' : ∀ s ∈ S, (J s).comp (O s) * Z = b s • Z := by
      intro s hs
      have hinj : (O s).IsInvertible := by
        obtain ⟨_,A,_,hr,hv⟩ := ho.2.2
        rw [hv s hs]
        exact (hr hs).2
      apply ContinuousLinearMap.ext
      intro y
      apply hinj.injective
      change O s (J s (O s (Z y))) = O s (b s • Z y)
      rw [map_smul,hz s hs]
      exact DFunLike.congr_fun (he s hs) (O s y)
    obtain ⟨C,hC,h⟩ := forward ⟨hL.1.symm,hL.2.1.symm,hL.2.2.symm⟩ (hL.2.2 ▸ hn) ho hj Z b he'
    refine ⟨C,hC,fun s hs => ?_⟩
    rw [show T.comp (O s) = (O s).comp Z from ContinuousLinearMap.ext fun y => (hz s hs y).symm]
    exact h s hs
  · exact ⟨0,le_rfl,fun s hs => False.elim (hne ⟨s,hs⟩)⟩

end ReturnBounds
open ReturnBounds

/-- Hermitian tests give uniform bounds on both sides of a mixed-return
invariant map and fix the phase of the eigenvalue on its image. -/
theorem returnBounds : ReturnBoundsStatement.{u,v} := by
  intro F _ _ _ _ _ X M L Q E _ _ Λ e τ N S H _ _ _ K _ _ _ i j J O hL hn hj ho T b ht hc he
  obtain ⟨C,_,hC⟩ := forward hL hn hj ho T b he
  obtain ⟨D,_,hD⟩ := reverse_bound hL hn hj ho T b hc he
  have hex : ∃ x, T x ≠ 0 := by
    by_contra! hz
    exact ht (ContinuousLinearMap.ext hz)
  obtain ⟨x,hx⟩ := hex
  obtain ⟨V,W,_,_,_,_,f,g,k,A,hfg,hk,h⟩ := levelTests hL hn hj ho (T x) 0 (Or.inl hx)
  have hf := hfg.resolve_right (by simp)
  let R := max 1 (max (A^2 / ‖k‖) (max C D))
  refine ⟨conj k / (‖k‖ : ℂ),R,div_ne_zero ((map_ne_zero _).mpr hk) (by simp [hk]),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun s hs => ?_⟩
  have h₁ := (h s hs).1 (T x) (J s (T x))
  have h₂ : O s (J s (T x)) = b s • T x := DFunLike.congr_fun (he s hs) x
  rw [h₂,map_smul] at h₁
  obtain ⟨hphase,hl⟩ := phase_lower hf hk h₁ ((h s hs).2 (T x))
  have hR : max (A^2 / ‖k‖) (max C D) ≤ R := le_max_right _ _
  have hR' := (le_max_right _ _).trans hR
  exact ⟨hphase,hl.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hR) (norm_nonneg _)),
    (hC s hs).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hR') (norm_nonneg _)),
    (hD s hs).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hR') (norm_nonneg _))⟩

end Langlands.Stabilization.Local.WeightedPadic
