import Langlands.Representation.Archimedean.CoverRadialMatrixCoefficient
import Langlands.Representation.RealReductive.ParabolicRootTrace

/-! # Bounds for the radial coefficients on a contracting split ray -/

set_option autoImplicit false

noncomputable section

open Langlands.Algebra Langlands.Algebra.UniversalEnveloping Langlands.Archimedean
open scoped InnerProductSpace TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (hp : IsFiniteCentralCover p)
  (π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p))
  (P : ParabolicPair R)

local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "D" => R.coverCompactFiniteLieAction p hp π

/-- The matrix coefficient on the lift of the ray \(s\mapsto\exp(-sH_0)\). -/
def coverJacquetCoefficient (s : ℝ) (u : V) : V →ₗ[ℂ] ℂ :=
  R.coverMatrixCoefficient p hp π (R.coverExp p (s • (-P.regularLie))) u

local notation "M" => R.coverJacquetCoefficient p hp π P

variable {R} in
private abbrev RootIndex :=
  Σ α : P.positiveRoots, Fin (Module.finrank ℝ (P.positiveRootSpace α))

private def nilradicalInclusion : P.nilradical →ₗ[ℝ] R.lieAlgebra :=
  Submodule.inclusion (by rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace]; exact inf_le_left)

private def rootDirection (i : RootIndex P) : R.lieAlgebra :=
  nilradicalInclusion R P (P.nilradicalRootBasis i)

private def rootValue (i : RootIndex P) : ℝ := i.1.val P.regularElement

private theorem rootValue_pos (i : RootIndex P) : 0 < rootValue R P i :=
  i.1.property.2

private theorem rootDirection_commutator (i : RootIndex P) :
    (↑(-P.regularLie) : 𝔸) * rootDirection R P i - rootDirection R P i * ↑(-P.regularLie) =
      (-rootValue R P i) • (rootDirection R P i : 𝔸) := by
  have h := (P.mem_rootSpace.mp (P.nilradicalRootBasis_mem i)).2 P.regularElement
  change P.regular * (rootDirection R P i : 𝔸) - (rootDirection R P i : 𝔸) * P.regular =
    rootValue R P i • (rootDirection R P i : 𝔸) at h
  change -P.regular * (rootDirection R P i : 𝔸) - (rootDirection R P i : 𝔸) * -P.regular = _
  rw [neg_smul, ← h, neg_mul, mul_neg]
  abel

private theorem one_tmul_sub_dagger_mem_kAlgebra (X : R.lieAlgebra) :
    (1 : ℂ) ⊗ₜ[ℝ] (X - R.daggerLie X) ∈ R.kAlgebra := by
  change _ ∈ R.kAlgebra.toSubmodule
  rw [R.kAlgebra_toSubmodule_eq_span]
  refine Submodule.subset_span ⟨X - R.daggerLie X, ?_, rfl⟩
  rw [SetLike.mem_coe, R.mem_realKAlgebra]
  change R.dagger ((X : 𝔸) - R.dagger X) = -((X : 𝔸) - R.dagger X)
  rw [R.dagger.linear.map_sub, R.dagger.apply_apply, neg_sub]

private theorem complexNilradical_le_span_roots :
    P.complexNilradical.toSubmodule ≤ Submodule.span ℂ
      (Set.range fun i : RootIndex P => (1 : ℂ) ⊗ₜ[ℝ] rootDirection R P i) := by
  let T : Submodule ℂ R.complexLieAlgebra :=
    Submodule.span ℂ (Set.range fun i : RootIndex P => (1 : ℂ) ⊗ₜ[ℝ] rootDirection R P i)
  change P.complexNilradical.toSubmodule ≤ T
  rw [P.complexNilradical_toSubmodule, Submodule.baseChange_eq_span]
  refine Submodule.span_le.mpr ?_
  intro y hy
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.mp hy
  let L := (TensorProduct.mk ℝ ℂ R.lieAlgebra 1).comp (nilradicalInclusion R P)
  have hspan : Submodule.span ℝ (Set.range P.nilradicalRootBasis) ≤
      (T.restrictScalars ℝ).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (1 : ℂ) ⊗ₜ[ℝ] rootDirection R P i ∈ T
    exact Submodule.subset_span (Set.mem_range_self i)
  exact hspan (P.nilradicalRootBasis.mem_span ⟨(X : 𝔸), hX⟩)

set_option maxHeartbeats 600000 in
private theorem nilradical_action_le {U T : Submodule ℂ V}
    (h : ∀ (i : RootIndex P) (v : V), v ∈ U → D (1 ⊗ₜ[ℝ] rootDirection R P i) v ∈ T) :
    Submodule.span ℂ {w | ∃ Y ∈ P.complexNilradical, ∃ v ∈ U, w = D Y v} ≤ T := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨Y, hY, v, hv, rfl⟩
  let A : R.complexLieAlgebra →ₗ[ℂ] V := (LinearMap.applyₗ (R := ℂ) v).comp (D).toLinearMap
  have hspan : Submodule.span ℂ (Set.range fun i : RootIndex P =>
      (1 : ℂ) ⊗ₜ[ℝ] rootDirection R P i) ≤ T.comap A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i v hv
  exact hspan (complexNilradical_le_span_roots R P hY)

private def radialBoundSpace (s₀ : ℝ) (N : ℝ → ℝ) (U : Submodule ℂ V) : Submodule ℂ V where
  carrier := {v | ∀ u ∈ U, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ s₀, ‖M s u v‖ ≤ C * N s}
  zero_mem' := fun _ _ => ⟨0, le_rfl, fun _ _ => by simp⟩
  add_mem' := by
    intro v w hv hw u hu
    obtain ⟨C, hC, hv⟩ := hv u hu
    obtain ⟨C', hC', hw⟩ := hw u hu
    refine ⟨C + C', add_nonneg hC hC', fun s hs => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hv s hs) (hw s hs))
  smul_mem' := by
    intro c v hv u hu
    obtain ⟨C, hC, hv⟩ := hv u hu
    refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun s hs => ?_⟩
    rw [map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv s hs) (norm_nonneg _)

set_option maxHeartbeats 500000 in
private theorem root_bound_of_compact_bounds {s₀ : ℝ} (hs₀ : 0 < s₀)
    {N : ℝ → ℝ} (U : Submodule ℂ V)
    (hU : ∀ X ∈ R.kAlgebra, ∀ u ∈ U, D X u ∈ U)
    (i : RootIndex P) (v : V) (hv : v ∈ radialBoundSpace R p hp π P s₀ N U)
    (hKv : D (1 ⊗ₜ[ℝ] (rootDirection R P i - R.daggerLie (rootDirection R P i))) v ∈
      radialBoundSpace R p hp π P s₀ N U) :
    D (1 ⊗ₜ[ℝ] rootDirection R P i) v ∈ radialBoundSpace R p hp π P s₀ N U := by
  let X := rootDirection R P i
  let K := X - R.daggerLie X
  let α := rootValue R P i
  let r := fun s : ℝ => Real.exp (s * -α)
  have hα : 0 < α := rootValue_pos R P i
  have hr₀ : r s₀ < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hs₀ (neg_neg_of_pos hα))
  have hr₀pos : 0 < r s₀ := Real.exp_pos _
  let δ := 1 - r s₀ ^ 2
  have hδ : 0 < δ := sub_pos.mpr (pow_lt_one₀ hr₀pos.le hr₀ (by decide))
  intro u hu
  have hKu : D (1 ⊗ₜ[ℝ] K) u ∈ U :=
    hU _ (one_tmul_sub_dagger_mem_kAlgebra R X) u hu
  obtain ⟨C₁, hC₁, h₁⟩ := hv _ hKu
  obtain ⟨C₂, hC₂, h₂⟩ := hKv u hu
  refine ⟨(C₁ + C₂) / δ, div_nonneg (add_nonneg hC₁ hC₂) hδ.le, fun s hs => ?_⟩
  have hrs : r s ≤ r s₀ := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_right hs (neg_nonpos.mpr hα.le))
  have hr : 0 < r s := Real.exp_pos _
  have hrle : r s ≤ 1 := hrs.trans hr₀.le
  have hrsq : r s ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hr.le hrle 2
  have hδs : δ ≤ 1 - r s ^ 2 := sub_le_sub_left (pow_le_pow_left₀ hr.le hrs 2) 1
  have hd := R.coverMatrixCoefficient_root_compact p hp π (-P.regularLie) X (-α) s
    (by change R.dagger (-P.regular) = -P.regular
        rw [show R.dagger (-P.regular) = -R.dagger P.regular from R.dagger.linear.map_neg _,
          P.dagger_regular])
    (rootDirection_commutator R P i) u v
  change (1 - (r s : ℂ) ^ 2) * M s u (D (1 ⊗ₜ[ℝ] X) v) =
    -(r s : ℂ) * M s (D (1 ⊗ₜ[ℝ] K) u) v -
      (r s : ℂ) ^ 2 * M s u (D (1 ⊗ₜ[ℝ] K) v) at hd
  have he : ‖(1 - (r s : ℂ) ^ 2)‖ = 1 - r s ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hrsq)]
  have hnorm := congrArg norm hd
  rw [norm_mul, he] at hnorm
  have hb : δ * ‖M s u (D (1 ⊗ₜ[ℝ] X) v)‖ ≤ (C₁ + C₂) * N s := calc
    _ ≤ (1 - r s ^ 2) * ‖M s u (D (1 ⊗ₜ[ℝ] X) v)‖ :=
      mul_le_mul_of_nonneg_right hδs (norm_nonneg _)
    _ ≤ ‖M s (D (1 ⊗ₜ[ℝ] K) u) v‖ + ‖M s u (D (1 ⊗ₜ[ℝ] K) v)‖ := by
      rw [hnorm]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_neg, Complex.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_left (norm_nonneg _) hrle
      · rw [norm_mul, ← Complex.ofReal_pow, Complex.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) hrsq
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (h₁ s hs) (h₂ s hs)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hδ).mpr (by simpa only [mul_comm _ δ] using hb)

omit [IsTopologicalGroup E] in
private theorem le_radialBoundSpace_of_bases (U W : Submodule ℂ V)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (bU : Module.Basis ι ℂ U) (bW : Module.Basis κ ℂ W)
    (s₀ : ℝ) :
    W ≤ radialBoundSpace R p hp π P s₀
      (fun s => ∑ i, ∑ k, ‖M s (bU i : V) (bW k : V)‖) U := by
  intro v hv u hu
  let a := bU.repr ⟨u, hu⟩
  let b := bW.repr ⟨v, hv⟩
  have hU : ∑ i, a i • (bU i : V) = u := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (bU.sum_repr ⟨u, hu⟩)
  have hW : ∑ k, b k • (bW k : V) = v := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (bW.sum_repr ⟨v, hv⟩)
  refine ⟨∑ i, ∑ k, ‖a i‖ * ‖b k‖, by positivity, fun s _ => ?_⟩
  have he : M s u v = ∑ i, ∑ k, (starRingEnd ℂ (a i)) * b k * M s (bU i : V) (bW k : V) := by
    rw [← hU, ← hW]
    simp only [coverJacquetCoefficient, R.coverMatrixCoefficient_apply, map_sum, map_smul,
      sum_inner, inner_sum, inner_smul_left, inner_smul_right, mul_assoc]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact (Finset.single_le_sum (f := fun k' => ‖M s (bU i : V) (bW k' : V)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i' => ∑ k', ‖M s (bU i' : V) (bW k' : V)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))

local notation "F" => moduleFiltration R.complexLieAlgebra (UniversalEnvelopingAlgebra.lift ℂ D)

set_option maxHeartbeats 600000 in
/-- Once the enveloping degree filtration has the Osborne recurrence and the generators
are compact Lie stable, every filtration piece has coefficient bounds from the fixed
piece where the recurrence starts. -/
theorem coverJacquetCoefficient_bound_of_filtration
    (U W : Submodule ℂ V)
    (hU : ∀ X ∈ R.kAlgebra, ∀ u ∈ U, D X u ∈ U)
    (hW : ∀ X ∈ R.kAlgebra, ∀ w ∈ W, D X w ∈ W)
    (d : ℕ) (hrec : ∀ m, d ≤ m → F W (m + 1) ≤ F W m ⊔
      Submodule.span ℂ {w | ∃ Y ∈ P.complexNilradical, ∃ v ∈ F W m, w = D Y v})
    {ι κ : Type*} [Fintype ι] [Fintype κ] (bU : Module.Basis ι ℂ U)
    (bF : Module.Basis κ ℂ (F W d)) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (u : V) (hu : u ∈ U) (v : V) (hv : ∃ m, v ∈ F W m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ s₀,
      ‖M s u v‖ ≤ C * ∑ i, ∑ k, ‖M s (bU i : V) (bF k).val‖ := by
  let N := fun s => ∑ i, ∑ k, ‖M s (bU i : V) (bF k).val‖
  let S := radialBoundSpace R p hp π P s₀ N U
  have hK (m : ℕ) (X : R.complexLieAlgebra) (hX : X ∈ R.kAlgebra)
      (w : V) (hw : w ∈ F W m) : D X w ∈ F W m := by
    have hXW (w' : V) (hw' : w' ∈ W) :
        UniversalEnvelopingAlgebra.lift ℂ D (UniversalEnvelopingAlgebra.ι ℂ X) w' ∈ W := by
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      exact hW X hX w' hw'
    simpa only [UniversalEnvelopingAlgebra.lift_ι_apply] using
      generator_mem_moduleFiltration_of_stable (UniversalEnvelopingAlgebra.lift ℂ D) W hXW m hw
  have hF (m : ℕ) : F W (d + m) ≤ S := by
    induction m with
    | zero =>
      simpa only [Nat.add_zero] using le_radialBoundSpace_of_bases R p hp π P U (F W d) bU bF s₀
    | succ m hm =>
      refine (hrec (d + m) (Nat.le_add_right _ _)).trans (sup_le hm ?_)
      apply nilradical_action_le R p hp π P
      intro i w hw
      let X := rootDirection R P i
      exact root_bound_of_compact_bounds R p hp π P hs₀ U hU i w (hm hw)
        (hm (hK (d + m) _ (one_tmul_sub_dagger_mem_kAlgebra R X) w hw))
  obtain ⟨m, hm⟩ := hv
  have hvS : v ∈ S := hF m (moduleFiltration_mono (UniversalEnvelopingAlgebra.lift ℂ D) W
    (Nat.le_add_left m d) hm)
  exact hvS u hu

private theorem exists_pos_le_rootValue : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ rootValue R P i := by
  classical
  let := P.positiveRoots_finite.fintype
  let weights := insert (1 : ℝ) (Finset.univ.image (rootValue R P))
  have hn : weights.Nonempty := Finset.insert_nonempty _ _
  refine ⟨weights.min' hn, ?_, fun i => weights.min'_le _ ?_⟩
  · have hm := Finset.min'_mem weights hn
    change weights.min' hn ∈ insert (1 : ℝ) (Finset.univ.image (rootValue R P)) at hm
    rcases Finset.mem_insert.mp hm with he | he
    · rw [he]
      exact zero_lt_one
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      rw [← hi]
      exact rootValue_pos R P i
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

set_option maxHeartbeats 600000 in
/-- If the minimal nilradical coinvariant quotient vanishes, then radial
coefficients along the contracting split ray decay at every exponential rate. -/
theorem coverJacquetCoefficient_rapid_decay (hfull : P.nilradicalActionSpan D = ⊤)
    (u v : V) (rate : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ 0, ‖M s u v‖ ≤ C * Real.exp (-rate * s) := by
  obtain ⟨ε, hε, hεi⟩ := exists_pos_le_rootValue R P
  let S := fun k : ℕ => radialBoundSpace R p hp π P 0
    (fun s => Real.exp (-((k : ℝ) * ε) * s)) ⊤
  have hspan : P.nilradicalActionSpan D ≤ Submodule.span ℂ
      {w | ∃ Y ∈ P.complexNilradical, ∃ v ∈ (⊤ : Submodule ℂ V), w = D Y v} := by
    refine iSup_le fun Y => ?_
    rintro _ ⟨v, rfl⟩
    exact Submodule.subset_span ⟨Y, Y.property, v, Submodule.mem_top, rfl⟩
  have hS (k : ℕ) : ⊤ ≤ S k := by
    induction k with
    | zero =>
      intro w _ u' _
      refine ⟨‖j u'‖ * ‖j w‖, by positivity, fun s _ => ?_⟩
      let g := R.coverExp p (s • (-P.regularLie))
      have hnorm : ‖π.action g (j w)‖ = ‖j w‖ := by
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), π.unitary, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
      change ‖R.coverMatrixCoefficient p hp π g u' w‖ ≤ _ * Real.exp (-((0 : ℕ) * ε) * s)
      simp only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one,
        R.coverMatrixCoefficient_apply]
      simpa only [hnorm] using (norm_inner_le_norm (𝕜 := ℂ) (j u') (π.action g (j w)))
    | succ k ih =>
      rw [← hfull]
      refine hspan.trans (nilradical_action_le R p hp π P ?_)
      intro i w _
      let X := rootDirection R P i
      let α := rootValue R P i
      have hw : w ∈ S k := ih Submodule.mem_top
      intro u' _
      obtain ⟨C, hC, hbound⟩ := hw (D (1 ⊗ₜ[ℝ] X) u') Submodule.mem_top
      refine ⟨C, hC, fun s hs => ?_⟩
      have hroot := R.coverMatrixCoefficient_root p hp π (-P.regularLie) X (-α) s
        (rootDirection_commutator R P i) u' w
      change M s u' (D (1 ⊗ₜ[ℝ] X) w) =
        -(Real.exp (s * -α) : ℂ) * M s (D (1 ⊗ₜ[ℝ] X) u') w at hroot
      change ‖M s u' (D (1 ⊗ₜ[ℝ] X) w)‖ ≤ C * Real.exp (-((↑(k + 1) : ℝ) * ε) * s)
      rw [hroot, norm_mul, norm_neg, Complex.norm_of_nonneg (Real.exp_pos _).le]
      calc
        _ ≤ Real.exp (s * -α) * (C * Real.exp (-((k : ℝ) * ε) * s)) :=
          mul_le_mul_of_nonneg_left (hbound s hs) (Real.exp_pos _).le
        _ = C * Real.exp (s * -α + -((k : ℝ) * ε) * s) := by rw [Real.exp_add]; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right (hεi i) hs]
  obtain ⟨k, hk⟩ := exists_nat_gt (rate / ε)
  have hk' : rate < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  have hv : v ∈ S k := hS k Submodule.mem_top
  obtain ⟨C, hC, hbound⟩ := hv u Submodule.mem_top
  refine ⟨C, hC, fun s hs => (hbound s hs).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hk'.le) hs)) hC

end Langlands.RealReductive.RealReductiveGroup
