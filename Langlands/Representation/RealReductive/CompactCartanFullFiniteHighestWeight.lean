import Langlands.Representation.RealReductive.CompactCartanFullHighestWeightQuotient
import Langlands.Representation.RealReductive.CompactCartanFiniteHighestWeight

/-! # Finite-dimensional highest-weight modules for the full Lie algebra -/

noncomputable section

open LieAlgebra Langlands.Algebra.HarishChandra Langlands.Archimedean

set_option autoImplicit false

universe u v w

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V]

local notation "L" => R.complexLieAlgebra
local notation "W" => (𝔱 →ₗ[ℝ] ℂ)

open private negCartanTrace negCartanTrace_pos negCartanTrace_apply
  negCartanTrace_compactCartanCorootMap from
  Langlands.Representation.RealReductive.CompactCartanWeightPairing
open private compactCartanWeight_add_nsmul_imaginary from
  Langlands.Representation.RealReductive.CompactCartanWeightReflection

open private eigenvalue_mem_of_spanning negCartanTrace_nonneg im_eval_lower_of_weightPairing_le from
  Langlands.Representation.RealReductive.CompactCartanFiniteHighestWeight
open private lie_eq_complexCartanForm from
  Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter

/-- The occurring Cartan weights of a full Lie algebra action. -/
def compactCartanFullWeights (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) : Set (𝔱 →ₗ[ℝ] ℂ) :=
  {μ | R.compactCartanWeightSpace d μ ≠ ⊥}

theorem mem_compactCartanFullWeights (𝔱 : LieSubalgebra ℝ R.lieAlgebra)
    {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} {μ : 𝔱 →ₗ[ℝ] ℂ} :
    μ ∈ R.compactCartanFullWeights 𝔱 d ↔
      ∃ x ∈ R.compactCartanWeightSpace d μ, x ≠ 0 :=
  Submodule.ne_bot_iff _

/-- A negative coroot weight reflects to an occurring weight by a positive
integral multiple of the root when both root operators are locally nilpotent. -/
theorem compactCartanReflectWeight_mem_fullWeights_of_neg (h𝔱 : R.IsCompactCartan 𝔱)
    {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} {α μ : W} (hα : R.IsRoot 𝔱 α)
    (hμ : μ ∈ R.compactCartanFullWeights 𝔱 d) (him : ∀ X : 𝔱, (μ X).re = 0)
    {E F : L} (hE : (E : L) ∈ R.rootSpace 𝔱 α) (hF : (F : L) ∈ R.rootSpace 𝔱 (-α))
    (ht : IsSl2Triple (R.compactCartanCorootElement α : L) E F)
    (hENil : ∀ y : V, ∃ i : ℕ, (d E ^ i) y = 0)
    (hFNil : ∀ y : V, ∃ i : ℕ, (d F ^ i) y = 0)
    (hc : R.compactCartanCorootEvaluation α μ < 0) :
    ∃ k : ℕ, 0 < k ∧ R.compactCartanCorootEvaluation α μ = -(k : ℝ) ∧
      R.compactCartanReflectWeight α μ ∈ R.compactCartanFullWeights 𝔱 d := by
  obtain ⟨x, hx, hx₀⟩ := (R.mem_compactCartanFullWeights 𝔱).mp hμ
  obtain ⟨q, hq, hq'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun i => (d F ^ i) x = 0) (by simpa using hx₀) (hFNil x)
  let y := (d F ^ q) x
  let τ := μ + q • (-α)
  let c := R.compactCartanCorootEvaluation α
  have hy : y ∈ R.compactCartanWeightSpace d τ :=
    R.pow_mem_compactCartanWeightSpace d hF hx q
  have heval : c τ = c μ - 2 * q := by
    simp only [τ, map_add, map_nsmul, map_neg, c,
      R.compactCartanCorootEvaluation_self h𝔱 hα, nsmul_eq_mul]
    ring
  have hτim : ∀ X : 𝔱, (τ X).re = 0 :=
    compactCartanWeight_add_nsmul_imaginary R him
      (fun X => by simp [(compactCartanRootNegation R 𝔱 h𝔱 α hα).1 X]) q
  let : LieRingModule (Module.End ℂ V) V := LieRingModule.ofAssociativeModule
  let : LieModule ℂ (Module.End ℂ V) V := LieModule.ofAssociativeModule
  let : LieRingModule L V := LieRingModule.compLieHom V d
  let : LieModule ℂ L V := LieModule.compLieHom V d
  have hp : ht.symm.HasPrimitiveVectorWith y (((2 : ℝ) * q - c μ : ℝ) : ℂ) := by
    refine ⟨hq, ?_, ?_⟩
    · change d (-(R.compactCartanCorootElement α : L)) y = _
      rw [map_neg, LinearMap.neg_apply, (R.mem_compactCartanWeightSpace_iff_complex).mp hy,
        ← neg_smul, R.compactCartanForm_corootElement h𝔱 hα hτim]
      change (-((c τ : ℝ) : ℂ)) • y = _
      rw [heval, ← Complex.ofReal_neg, neg_sub]
    · change d F ((d F ^ q) x) = 0
      rw [← Module.End.mul_apply, ← pow_succ']
      exact hq'
  obtain ⟨m, hm⟩ := sl2PrimitiveWeight_exists_nat_of_lowering_pow_eq_zero hp (hENil y)
  have hmR : 2 * (q : ℝ) - c μ = (m : ℝ) := by simpa using congrArg Complex.re hm
  have hq₂ : 2 * q < m := by
    exact_mod_cast (show (2 : ℝ) * q < (m : ℝ) by linarith)
  let k := m - 2 * q
  have hk : 0 < k := Nat.sub_pos_of_lt hq₂
  have hkR : c μ = -(k : ℝ) := by
    change c μ = -((m - 2 * q : ℕ) : ℝ)
    rw [Nat.cast_sub hq₂.le, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hnz : (d E ^ (m - q)) y ≠ 0 :=
    hp.pow_toEnd_f_ne_zero_of_eq_nat hm (Nat.sub_le m q)
  have hw := R.pow_mem_compactCartanWeightSpace d hE hy (m - q)
  have hshift : τ + (m - q) • α = R.compactCartanReflectWeight α μ := by
    have he : m - q = q + k := by omega
    rw [R.compactCartanReflectWeight_apply, show R.compactCartanCorootEvaluation α μ = _ from hkR,
      neg_smul, sub_neg_eq_add, Nat.cast_smul_eq_nsmul, he, add_nsmul]
    dsimp only [τ]
    rw [smul_neg]
    abel
  exact ⟨k, hk, hkR, (R.mem_compactCartanFullWeights 𝔱).mpr ⟨_, hshift ▸ hw, hnz⟩⟩

/-- Dominance on the simple roots implies dominance on all positive roots. -/
theorem isDominant_of_simple_full (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {ν : W}
    (hs : ∀ α, IsSimpleRoot Δ α → 0 ≤ R.rootPairing 𝔱 ν α) :
    R.IsDominant 𝔱 Δ ν := by
  classical
  let S := R.positiveRootsFinset h𝔱 hΔ
  have hmem {α : W} : α ∈ S ↔ α ∈ Δ := R.mem_positiveRootsFinset h𝔱 hΔ
  obtain ⟨X₀, _, hΔeq⟩ := hΔ
  let p : W →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X₀
  have hp (α : W) (hα : α ∈ Δ) : 0 < p α := (hΔeq ▸ hα).2
  let height (α : W) := (S.filter fun β => p β < p α).card
  have hlt {α β : W} (hβ : β ∈ Δ) (h : p β < p α) :
      height β < height α := by
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset fun γ hγ => ?_).2
      ⟨β, Finset.mem_filter.mpr ⟨hmem.mpr hβ, h⟩, fun hh => (Finset.mem_filter.mp hh).2.false⟩
    obtain ⟨hγ, hγlt⟩ := Finset.mem_filter.mp hγ
    exact Finset.mem_filter.mpr ⟨hγ, hγlt.trans h⟩
  intro α hα
  suffices hn : ∀ n : ℕ, ∀ β ∈ Δ, height β = n → 0 ≤ R.rootPairing 𝔱 ν β
    from hn _ α hα rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro β hβ hheight
    by_cases hsimple : IsSimpleRoot Δ β
    · exact hs β hsimple
    · obtain ⟨γ, hγ, δ, hδ, rfl⟩ :
          ∃ γ ∈ Δ, ∃ δ ∈ Δ, β = γ + δ := by
        by_contra! h
        exact hsimple ⟨hβ, h⟩
      have hγlt : height γ < n := hheight ▸ hlt hγ (by
        rw [map_add]
        exact lt_add_of_pos_right _ (hp δ hδ))
      have hδlt : height δ < n := hheight ▸ hlt hδ (by
        rw [map_add]
        exact lt_add_of_pos_left _ (hp γ hγ))
      rw [R.rootPairing_add h𝔱.2]
      exact add_nonneg (ih _ hγlt γ hγ rfl) (ih _ hδlt δ hδ rfl)

private theorem exists_dominant_of_compactCartanFullWeights
    (hI : R.IsInnerType) (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} (X₀ : 𝔱) (hΔeq : Δ = R.positiveRootsOf 𝔱 X₀)
    (U : ℝ) (hupper : ∀ μ ∈ R.compactCartanFullWeights 𝔱 d, (μ X₀).im ≤ U)
    (hreflect : ∀ α, IsSimpleRoot Δ α →
      ∀ μ ∈ R.compactCartanFullWeights 𝔱 d, (∀ X : 𝔱, (μ X).re = 0) →
        R.compactCartanCorootEvaluation α μ < 0 →
        ∃ k : ℕ, 0 < k ∧ R.compactCartanCorootEvaluation α μ = -(k : ℝ) ∧
          R.compactCartanReflectWeight α μ ∈ R.compactCartanFullWeights 𝔱 d)
    {μ : W} (hμ : μ ∈ R.compactCartanFullWeights 𝔱 d) (him : ∀ X : 𝔱, (μ X).re = 0) :
    ∃ τ ∈ R.compactCartanFullWeights 𝔱 d, R.IsDominant 𝔱 Δ τ ∧
      R.compactCartanWeightPairing 𝔱 h𝔱 τ τ = R.compactCartanWeightPairing 𝔱 h𝔱 μ μ := by
  classical
  let P := R.positiveRootsFinset h𝔱 hΔ
  let p : W →ₗ[ℝ] ℝ := Complex.imLm.comp (LinearMap.applyₗ X₀)
  have hp (α : W) (ha : α ∈ Δ) : 0 < p α := (hΔeq ▸ ha).2
  let D := insert (1 : ℝ) (P.image p)
  let δ := D.min' (Finset.insert_nonempty _ _)
  have hdpos : 0 < δ := by
    rcases Finset.mem_insert.mp (Finset.min'_mem D (Finset.insert_nonempty _ _)) with h | h
    · change δ = 1 at h
      rw [h]
      exact zero_lt_one
    · obtain ⟨α, ha, he⟩ := Finset.mem_image.mp h
      change p α = δ at he
      rw [← he]
      exact hp α ((R.mem_positiveRootsFinset h𝔱 hΔ).mp ha)
  have hδ (α : W) (ha : α ∈ Δ) : δ ≤ p α :=
    Finset.min'_le D _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨α, (R.mem_positiveRootsFinset h𝔱 hΔ).mpr ha, rfl⟩))
  let B := R.compactCartanWeightPairing 𝔱 h𝔱
  suffices h : ∀ n : ℕ, ∀ σ ∈ R.compactCartanFullWeights 𝔱 d,
      (∀ X : 𝔱, (σ X).re = 0) → U < p σ + n * δ →
      ∃ τ ∈ R.compactCartanFullWeights 𝔱 d, R.IsDominant 𝔱 Δ τ ∧
        B τ τ = B σ σ by
    obtain ⟨n, hn⟩ := exists_nat_gt ((U - p μ) / δ)
    have hn' := (div_lt_iff₀ hdpos).mp hn
    exact h n μ hμ him (by linarith)
  intro n
  induction n with
  | zero =>
    intro σ hσ _ hn
    have hle : p σ ≤ U := hupper σ hσ
    exact False.elim (hle.not_gt (by simpa using hn))
  | succ n ih =>
    intro σ hσ hσim hn
    by_cases hdom : R.IsDominant 𝔱 Δ σ
    · exact ⟨σ, hσ, hdom, rfl⟩
    · have hnot := mt (R.isDominant_of_simple_full h𝔱 hΔ) hdom
      push Not at hnot
      obtain ⟨α, hs, hpair⟩ := hnot
      have hroot := (IsPositiveSystem.isRoot R 𝔱 hΔ hs.1)
      have hneg : R.compactCartanCorootEvaluation α σ < 0 := by
        rw [R.compactCartanCorootEvaluation_apply]
        exact mul_neg_of_pos_of_neg (div_pos (by norm_num)
          (R.rootPairing_self_pos_of_isEllipticCartan hI h𝔱.isEllipticCartan hroot)) hpair
      obtain ⟨k, hk, hc, hτ⟩ := hreflect α hs σ hσ hσim hneg
      let τ := R.compactCartanReflectWeight α σ
      have he : τ = σ + k • α := by
        change R.compactCartanReflectWeight α σ = _
        rw [R.compactCartanReflectWeight_apply, hc, neg_smul, sub_neg_eq_add,
          Nat.cast_smul_eq_nsmul]
      have hτim : ∀ X : 𝔱, (τ X).re = 0 := by
        rw [he]
        exact compactCartanWeight_add_nsmul_imaginary R hσim
          (compactCartanRootNegation R 𝔱 h𝔱 α hroot).1 k
      have hle : p σ + δ ≤ p τ := by
        rw [he, map_add, map_nsmul, nsmul_eq_mul]
        have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℕ) ≤ k from hk)
        exact add_le_add_right ((hδ α hs.1).trans
          (le_mul_of_one_le_left (hp α hs.1).le hkR)) _
      obtain ⟨η, hη, hηdom, hηnorm⟩ := ih τ hτ hτim (by
        push_cast at hn
        linarith)
      exact ⟨η, hη, hηdom, hηnorm.trans (R.compactCartanWeightPairing_reflect_self h𝔱 hroot σ)⟩

set_option maxHeartbeats 800000 in
/-- Local nilpotence for each simple root triple makes a cyclic full
highest-weight module with imaginary highest weight finite-dimensional. -/
theorem finiteDimensional_of_cyclic_fullHighestWeight
    (hI : R.IsInnerType) (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} {ν : W} {x : V}
    (hν : ∀ X : 𝔱, (ν X).re = 0)
    (hx : x ∈ R.compactCartanHighestWeightSpace Δ d ν)
    (hcyc : cyclicLieSubmodule d x = ⊤)
    (hnil : ∀ α, IsSimpleRoot Δ α →
      ∃ (E F : L), (E : L) ∈ R.rootSpace 𝔱 α ∧ (F : L) ∈ R.rootSpace 𝔱 (-α) ∧
        IsSl2Triple (R.compactCartanCorootElement α : L) E F ∧
        ∀ y : V, (∃ i : ℕ, (d E ^ i) y = 0) ∧ ∃ j : ℕ, (d F ^ j) y = 0) :
    FiniteDimensional ℂ V := by
  classical
  obtain ⟨X₀, hreg, hΔeq⟩ := hΔ
  have hΔ : R.IsPositiveSystem 𝔱 Δ := ⟨X₀, hreg, hΔeq⟩
  let X := -Complex.I • R.complexCartanOne X₀
  let Z := X
  obtain ⟨B, β, hbForm, hbRoot, _⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hreg
  have hbPos := R.sortedWeightBasis_realWeight_pos_iff hΔeq B hbForm hbRoot
  obtain ⟨hxw, hxk⟩ := (R.mem_compactCartanHighestWeightSpace_complex).mp hx
  let b := B.b.reindex Fin.revPerm
  let γ (i : Fin B.n) := β i.rev
  let grade (i : Fin B.n) := realWeight B.w Z i.rev
  have hb (i : Fin B.n) : b i = B.b i.rev := by
    change (B.b.reindex Fin.revPerm) i = _
    rw [Module.Basis.reindex_apply, Fin.revPerm_symm]
    rfl
  have hbγ (i : Fin B.n) : b i ∈ R.rootSpace 𝔱 (γ i) := by
    rw [hb]
    exact hbRoot _
  have hgrade (i : Fin B.n) : grade i = (γ i X₀).im := by
    change (B.w i.rev X).re = _
    rw [hbForm, R.complexCartanForm_grade_re]
  have hroot (i : Fin B.n) (hi : γ i ≠ 0) : R.IsRoot 𝔱 (γ i) :=
    ⟨hi, (Submodule.ne_bot_iff _).mpr ⟨_, hbγ i, b.ne_zero i⟩⟩
  have hnegative (i : Fin B.n) (hi : grade i < 0) : -γ i ∈ Δ := by
    have hne : γ i ≠ 0 := by
      intro he
      simp [hgrade, he] at hi
    rw [hΔeq]
    refine ⟨(compactCartanRootNegation R 𝔱 h𝔱 _ (hroot i hne)).2, ?_⟩
    change 0 < (-(γ i X₀)).im
    rw [Complex.neg_im, ← hgrade]
    exact neg_pos.mpr hi
  have him (i : Fin B.n) (Y : 𝔱) : (γ i Y).re = 0 := by
    by_cases h : γ i = 0
    · simp [h]
    · exact (compactCartanRootNegation R 𝔱 h𝔱 _ (hroot i h)).1 Y
  have hmono : Monotone grade := fun _ _ hij => B.antitone (Fin.rev_le_rev.mpr hij)
  have hbracket (i : Fin B.n) : ⁅(Z : L), b i⁆ = (grade i : ℂ) • b i := by
    change ⁅(X : L), b i⁆ = _
    rw [lie_eq_complexCartanForm R (hbγ i),
      R.complexCartanForm_grade_eq_of_imaginary _ _ (him i X₀), hgrade]
  have hline (i : Fin B.n) (hi : 0 ≤ grade i) : d (b i) x ∈ ℂ ∙ x := by
    rw [hb]
    rcases hi.eq_or_lt with hg | hg
    · let Y : R.complexCartanSubalgebra 𝔱 := ⟨B.b i.rev, (B.zero _ hg.symm).1⟩
      have he : (Y : L) = B.b i.rev := rfl
      rw [← he, hxw]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
    · rw [hxk (γ i) ((hbPos i.rev).mp hg) _ (hbRoot i.rev)]
      exact Submodule.zero_mem _
  let J := {l : List (Fin B.n) // ∀ i ∈ l, grade i < 0}
  let y (l : J) := basisWordVector b d x l.1
  let wt (l : J) : W := ν + (l.1.map γ).sum
  have hspan : Submodule.span ℂ (Set.range y) = ⊤ :=
    (cyclicLieSubmodule_eq_span_negativeWords b d x grade hmono hline).symm.trans hcyc
  have hwt (l : J) : y l ∈ R.compactCartanWeightSpace d (wt l) := by
    apply (R.mem_compactCartanWeightSpace).mpr
    intro Y
    let Yc := R.complexCartanOne Y
    have he := basisWordVector_eigen b d x (Yc : L) (ν Y)
      (by simpa only [Yc, R.complexCartanForm_one] using hxw Yc) (fun i => γ i Y)
      (fun i => by
        simpa only [Yc, R.complexCartanForm_one] using
          lie_eq_complexCartanForm R (hbγ i) Yc) l.1
    let f : W →ₗ[ℝ] ℂ := LinearMap.applyₗ Y
    change d Yc (y l) = f (wt l) • y l
    simp only [wt, map_add, map_list_sum, List.map_map]
    exact he
  have hwtim (l : J) (Y : 𝔱) : ((wt l) Y).re = 0 := by
    let r : W →ₗ[ℝ] ℝ := Complex.reLm.comp (LinearMap.applyₗ Y)
    change r (wt l) = 0
    have hr (m : List (Fin B.n)) : r (m.map γ).sum = 0 := by
      induction m with
      | nil => simp
      | cons i m ih =>
        simp only [List.map_cons, List.sum_cons, map_add, show r (γ i) = 0 from him i Y, ih, add_zero]
    change r (ν + (l.1.map γ).sum) = 0
    rw [map_add, show r ν = 0 from hν Y, hr, add_zero]
  have hupper (Y : 𝔱) (hY : ∀ α ∈ Δ, 0 ≤ (α Y).im)
      (μ : W) (hμ : μ ∈ R.compactCartanFullWeights 𝔱 d) : (μ Y).im ≤ (ν Y).im := by
    obtain ⟨w, hw, hw₀⟩ := (R.mem_compactCartanFullWeights 𝔱).mp hμ
    let T := d (-Complex.I • R.complexCartanOne Y : R.complexCartanSubalgebra 𝔱)
    let Q := {a : ℂ | a.re ≤ (ν Y).im}
    have hwe : w ∈ T.eigenspace (R.complexCartanForm μ (-Complex.I • R.complexCartanOne Y)) :=
      Module.End.mem_eigenspace_iff.mpr ((R.mem_compactCartanWeightSpace_iff_complex).mp hw _)
    have hp := eigenvalue_mem_of_spanning hspan (P := Q) (T := T) ?_ hwe hw₀
    · change (R.complexCartanForm μ (-Complex.I • R.complexCartanOne Y)).re ≤ _ at hp
      rwa [R.complexCartanForm_grade_re] at hp
    · rintro _ ⟨l, rfl⟩ _
      refine ⟨R.complexCartanForm (wt l) (-Complex.I • R.complexCartanOne Y), ?_,
        Module.End.mem_eigenspace_iff.mpr ((R.mem_compactCartanWeightSpace_iff_complex).mp
          (hwt l) _)⟩
      change (R.complexCartanForm (wt l) (-Complex.I • R.complexCartanOne Y)).re ≤ _
      rw [R.complexCartanForm_grade_re]
      let p : W →ₗ[ℝ] ℝ := Complex.imLm.comp (LinearMap.applyₗ Y)
      have hp (m : List (Fin B.n)) (hm : ∀ i ∈ m, grade i < 0) : p (m.map γ).sum ≤ 0 := by
        induction m with
        | nil => simp
        | cons i m ih =>
          simp only [List.map_cons, List.sum_cons, map_add]
          have hi := hY _ (hnegative i (hm i (List.mem_cons_self ..)))
          change 0 ≤ p (-γ i) at hi
          rw [map_neg] at hi
          exact add_nonpos (neg_nonneg.mp hi) (ih fun j hj => hm j (List.mem_cons_of_mem _ hj))
      change p (ν + (l.1.map γ).sum) ≤ p ν
      rw [map_add]
      exact add_le_of_nonpos_right (hp _ l.2)
  let q := R.compactCartanWeightPairing 𝔱 h𝔱
  have hsquare (μ : W) (hμ : μ ∈ R.compactCartanFullWeights 𝔱 d)
      (hμim : ∀ Y : 𝔱, (μ Y).re = 0) : q μ μ ≤ q ν ν := by
    have hupper₀ : ∀ η ∈ R.compactCartanFullWeights 𝔱 d, (η X₀).im ≤ (ν X₀).im :=
      hupper X₀ fun _ h => (hΔeq ▸ h).2.le
    obtain ⟨τ, hτ, hτdom, hτnorm⟩ :=
      exists_dominant_of_compactCartanFullWeights R hI h𝔱 hΔ X₀ hΔeq _ hupper₀
        (fun α hs η hη hηim hneg => by
          obtain ⟨E, F, hE, hF, ht, hloc⟩ := hnil α hs
          exact R.compactCartanReflectWeight_mem_fullWeights_of_neg h𝔱 (IsPositiveSystem.isRoot R 𝔱 hΔ hs.1) hη hηim hE hF ht
            (fun v => (hloc v).1) (fun v => (hloc v).2) hneg) hμ hμim
    have hval (η : W) : (η (R.corootVector 𝔱 τ)).im = q η τ :=
      (R.compactCartanWeightPairing_eq_rootPairing 𝔱 h𝔱 η τ).symm
    have hsym (η σ : W) : q η σ = q σ η := R.compactCartanWeightPairing_comm 𝔱 h𝔱 η σ
    have hpos (α : W) (hα : α ∈ Δ) :
        0 ≤ (α (R.corootVector 𝔱 τ)).im := by
      rw [hval, hsym, show q τ α = R.rootPairing 𝔱 τ α from
        R.compactCartanWeightPairing_eq_rootPairing 𝔱 h𝔱 τ α]
      exact hτdom α hα
    have hle := hupper (R.corootVector 𝔱 τ) hpos τ hτ
    rw [hval, hval] at hle
    have hsq : 0 ≤ q (ν - τ) (ν - τ) :=
      negCartanTrace_nonneg R h𝔱 (R.compactCartanCorootMap 𝔱 h𝔱 (ν - τ))
    simp only [map_sub, LinearMap.sub_apply, hsym τ ν] at hsq
    rw [← hτnorm]
    linarith
  let lower := -(q ν ν + negCartanTrace R 𝔱 X₀ X₀) / 2
  have hbound (a : ℂ) (ha : (d Z).eigenspace a ≠ ⊥) : lower ≤ a.re := by
    obtain ⟨w, hw, hw₀⟩ := (Submodule.ne_bot_iff _).mp ha
    have hbnd := eigenvalue_mem_of_spanning hspan (P := {c | lower ≤ c.re}) ?_ hw hw₀
    · exact hbnd
    · rintro _ ⟨l, rfl⟩ hnz
      have hμ := (R.mem_compactCartanFullWeights 𝔱).mpr ⟨y l, hwt l, hnz⟩
      refine ⟨R.complexCartanForm (wt l) X, ?_,
        Module.End.mem_eigenspace_iff.mpr ((R.mem_compactCartanWeightSpace_iff_complex).mp
          (hwt l) X)⟩
      change lower ≤ (R.complexCartanForm (wt l) X).re
      rw [R.complexCartanForm_grade_re]
      exact im_eval_lower_of_weightPairing_le R h𝔱 (hsquare _ hμ (hwtim l)) X₀
  exact finiteDimensional_of_cyclic_highestWeight_of_bounded b d x Z
    (R.complexCartanForm ν X) (hxw X) grade hmono hbracket hline hcyc lower hbound

/-- A dominant analytically integral weight for a connected group
occurs as the highest weight of a finite-dimensional full Lie algebra module. -/
theorem exists_finiteDimensional_fullHighestWeightModule [ConnectedSpace G]
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {ν : W} (hν : R.IsDominant 𝔱 Δ ν ∧ R.IsAnalyticallyIntegral 𝔱 ν) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : FiniteDimensional ℂ M)
      (d : L →ₗ⁅ℂ⁆ Module.End ℂ M) (x : M), x ≠ 0 ∧
      x ∈ R.compactCartanHighestWeightSpace Δ d ν ∧ cyclicLieSubmodule d x = ⊤ := by
  obtain ⟨M, _, _, d, x, hx₀, hx, hcyc, hnil⟩ :=
    R.exists_integrable_fullHighestWeightModule h𝔱 hΔ hν
  exact ⟨M, inferInstance, inferInstance, R.finiteDimensional_of_cyclic_fullHighestWeight
    R.isInnerType_of_connectedSpace h𝔱 hΔ (R.re_eq_zero_of_isAnalyticallyIntegral h𝔱 hν.2)
    hx hcyc hnil, d, x, hx₀, hx, hcyc⟩

end Langlands.RealReductive.RealReductiveGroup
