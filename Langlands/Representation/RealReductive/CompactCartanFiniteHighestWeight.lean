import Langlands.Representation.RealReductive.CompactCartanWeightReflection
import Langlands.Algebra.HarishChandra.HighestWeightNegativeWords

/-! # Finite-dimensional compact highest-weight modules -/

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
local notation "K" => R.kAlgebra
local notation "W" => (𝔱 →ₗ[ℝ] ℂ)

open private negCartanTrace negCartanTrace_pos negCartanTrace_apply
  negCartanTrace_compactCartanCorootMap from
  Langlands.Representation.RealReductive.CompactCartanWeightPairing
open private compactCartanWeight_add_nsmul_imaginary from
  Langlands.Representation.RealReductive.CompactCartanWeightReflection

/-- The compact Cartan element whose grading eigenvalue on an imaginary weight
is the imaginary part of that weight evaluated on `X`. -/
def compactCartanGradingElement (h𝔱 : R.IsCompactCartan 𝔱) (X : 𝔱) : R.complexCartanInK h𝔱 :=
  R.complexCartanInKEquiv h𝔱 (-Complex.I • R.complexCartanOne X)

private theorem eigenvalue_mem_of_spanning {T : Module.End ℂ V}
    {S : Set V} (hS : Submodule.span ℂ S = ⊤) {P : Set ℂ}
    (hvec : ∀ y ∈ S, y ≠ 0 → ∃ c ∈ P, y ∈ T.eigenspace c)
    {c : ℂ} {y : V} (hy : y ∈ T.eigenspace c) (hy₀ : y ≠ 0) : c ∈ P := by
  by_contra hc
  have hspan : Submodule.span ℂ S ≤ ⨆ a ∈ P, T.eigenspace a := by
    apply Submodule.span_le.mpr
    intro z hz
    by_cases hz₀ : z = 0
    · simp [hz₀]
    · obtain ⟨a, ha, he⟩ := hvec z hz hz₀
      exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha he)
  have hdisj := T.eigenspaces_iSupIndep.disjoint_biSup hc
  exact hy₀ ((Submodule.disjoint_def.mp hdisj) y hy (hspan (hS.symm ▸ Submodule.mem_top)))

private theorem negCartanTrace_nonneg (h𝔱 : R.IsCompactCartan 𝔱) (X : 𝔱) :
    0 ≤ negCartanTrace R 𝔱 X X := by
  by_cases hx : X = 0
  · simp [hx]
  · exact (negCartanTrace_pos R 𝔱 h𝔱 hx).le

private theorem im_eval_lower_of_weightPairing_le (h𝔱 : R.IsCompactCartan 𝔱)
    {μ : W} {B : ℝ} (hμ : R.compactCartanWeightPairing 𝔱 h𝔱 μ μ ≤ B) (X : 𝔱) :
    -(B + negCartanTrace R 𝔱 X X) / 2 ≤ (μ X).im := by
  let Z := R.compactCartanCorootMap 𝔱 h𝔱 μ
  let q := negCartanTrace R 𝔱
  have hZX : q Z X = (μ X).im := negCartanTrace_compactCartanCorootMap R 𝔱 h𝔱 μ X
  have hXZ : q X Z = q Z X := by
    change negCartanTrace R 𝔱 X Z = negCartanTrace R 𝔱 Z X
    rw [negCartanTrace_apply, negCartanTrace_apply, R.lieAlgebraTraceForm_symmetric]
  have h := negCartanTrace_nonneg R h𝔱 (Z + X)
  change 0 ≤ q (Z + X) (Z + X) at h
  simp only [map_add, LinearMap.add_apply, hXZ, hZX] at h
  change q Z Z ≤ B at hμ
  change -(B + q X X) / 2 ≤ (μ X).im
  linarith

private theorem exists_dominant_of_compactCartanKWeights
    (hI : R.IsInnerType) (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {d : K →ₗ⁅ℂ⁆ Module.End ℂ V} (X₀ : 𝔱) (hΔeq : Δ = R.positiveRootsOf 𝔱 X₀)
    (U : ℝ) (hupper : ∀ μ ∈ R.compactCartanKWeights h𝔱 d, (μ X₀).im ≤ U)
    (hreflect : ∀ α, IsSimpleRoot (R.compactPositiveRoots Δ) α →
      ∀ μ ∈ R.compactCartanKWeights h𝔱 d, (∀ X : 𝔱, (μ X).re = 0) →
        R.compactCartanCorootEvaluation α μ < 0 →
        ∃ k : ℕ, 0 < k ∧ R.compactCartanCorootEvaluation α μ = -(k : ℝ) ∧
          R.compactCartanReflectWeight α μ ∈ R.compactCartanKWeights h𝔱 d)
    {μ : W} (hμ : μ ∈ R.compactCartanKWeights h𝔱 d) (him : ∀ X : 𝔱, (μ X).re = 0) :
    ∃ τ ∈ R.compactCartanKWeights h𝔱 d, R.IsDominant 𝔱 (R.compactPositiveRoots Δ) τ ∧
      R.compactCartanWeightPairing 𝔱 h𝔱 τ τ = R.compactCartanWeightPairing 𝔱 h𝔱 μ μ := by
  classical
  let P := R.compactPositiveRootsFinset h𝔱 hΔ
  let p : W →ₗ[ℝ] ℝ := Complex.imLm.comp (LinearMap.applyₗ X₀)
  have hp (α : W) (ha : α ∈ R.compactPositiveRoots Δ) : 0 < p α := (hΔeq ▸ ha.1).2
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
      exact hp α ((R.mem_compactPositiveRootsFinset h𝔱 hΔ).mp ha)
  have hδ (α : W) (ha : α ∈ R.compactPositiveRoots Δ) : δ ≤ p α :=
    Finset.min'_le D _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨α, (R.mem_compactPositiveRootsFinset h𝔱 hΔ).mpr ha, rfl⟩))
  let B := R.compactCartanWeightPairing 𝔱 h𝔱
  suffices h : ∀ n : ℕ, ∀ σ ∈ R.compactCartanKWeights h𝔱 d,
      (∀ X : 𝔱, (σ X).re = 0) → U < p σ + n * δ →
      ∃ τ ∈ R.compactCartanKWeights h𝔱 d, R.IsDominant 𝔱 (R.compactPositiveRoots Δ) τ ∧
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
    by_cases hdom : R.IsDominant 𝔱 (R.compactPositiveRoots Δ) σ
    · exact ⟨σ, hσ, hdom, rfl⟩
    · have hnot := mt (R.isDominant_compactPositiveRoots_of_simple h𝔱 hΔ) hdom
      push Not at hnot
      obtain ⟨α, hs, hpair⟩ := hnot
      have hroot := hs.1.2.1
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

/-- Local nilpotence for each simple root triple makes a cyclic compact
highest-weight module with imaginary highest weight finite-dimensional. -/
theorem finiteDimensional_of_cyclic_compactCartanHighestWeight
    (hI : R.IsInnerType) (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {d : K →ₗ⁅ℂ⁆ Module.End ℂ V} {ν : W} {x : V}
    (hν : ∀ X : 𝔱, (ν X).re = 0)
    (hx : x ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ d ν)
    (hcyc : cyclicLieSubmodule d x = ⊤)
    (hnil : ∀ α, IsSimpleRoot (R.compactPositiveRoots Δ) α →
      ∃ (E F : K), (E : L) ∈ R.rootSpace 𝔱 α ∧ (F : L) ∈ R.rootSpace 𝔱 (-α) ∧
        IsSl2Triple (R.complexCartanInKEquiv h𝔱 (R.compactCartanCorootElement α) : K) E F ∧
        ∀ y : V, (∃ i : ℕ, (d E ^ i) y = 0) ∧ ∃ j : ℕ, (d F ^ j) y = 0) :
    FiniteDimensional ℂ V := by
  classical
  obtain ⟨X₀, hreg, hΔeq⟩ := hΔ
  have hΔ : R.IsPositiveSystem 𝔱 Δ := ⟨X₀, hreg, hΔeq⟩
  let e := R.complexCartanInKEquiv h𝔱
  let X := -Complex.I • R.complexCartanOne X₀
  let Z := R.compactCartanGradingElement h𝔱 X₀
  obtain ⟨B, β, hbForm, hbRoot, hbPos, _⟩ := R.exists_sortedWeightBasis_kAlgebra h𝔱 X₀ hreg hΔeq
  obtain ⟨hxw, hxk⟩ := (R.mem_compactCartanKHighestWeightSpace h𝔱).mp hx
  let b := B.b.reindex Fin.revPerm
  let γ (i : Fin B.n) := β i.rev
  let grade (i : Fin B.n) := realWeight B.w Z i.rev
  have hb (i : Fin B.n) : b i = B.b i.rev := by
    change (B.b.reindex Fin.revPerm) i = _
    rw [Module.Basis.reindex_apply, Fin.revPerm_symm]
    rfl
  have hbγ (i : Fin B.n) : ((b i : K) : L) ∈ R.rootSpace 𝔱 (γ i) := by
    rw [hb]
    exact hbRoot _
  have hgrade (i : Fin B.n) : grade i = (γ i X₀).im := by
    change (B.w i.rev (e X)).re = _
    rw [hbForm, R.complexCartanForm_grade_re]
  have hroot (i : Fin B.n) (hi : γ i ≠ 0) : R.IsRoot 𝔱 (γ i) :=
    ⟨hi, (Submodule.ne_bot_iff _).mpr ⟨_, hbγ i, fun he => b.ne_zero i (Subtype.ext he)⟩⟩
  have hnegative (i : Fin B.n) (hi : grade i < 0) : -γ i ∈ R.compactPositiveRoots Δ := by
    have hne : γ i ≠ 0 := by
      intro he
      simp [hgrade, he] at hi
    have hc := (R.isCompactRoot_iff_mem_kAlgebra_of_rootVector h𝔱 hne (hbγ i)
      (fun he => b.ne_zero i (Subtype.ext he))).mpr (b i).property
    have hc' := (R.isCompactRoot_neg_iff h𝔱 (γ i)).mpr hc
    refine ⟨?_, hc'⟩
    rw [hΔeq]
    refine ⟨hc'.1, ?_⟩
    change 0 < (-(γ i X₀)).im
    rw [Complex.neg_im, ← hgrade]
    exact neg_pos.mpr hi
  have him (i : Fin B.n) (Y : 𝔱) : (γ i Y).re = 0 := by
    by_cases h : γ i = 0
    · simp [h]
    · exact (compactCartanRootNegation R 𝔱 h𝔱 _ (hroot i h)).1 Y
  have hmono : Monotone grade := fun _ _ hij => B.antitone (Fin.rev_le_rev.mpr hij)
  have hbracket (i : Fin B.n) : ⁅(Z : K), b i⁆ = (grade i : ℂ) • b i := by
    change ⁅(e X : K), b i⁆ = _
    rw [R.lie_kAlgebra_eq_complexCartanForm h𝔱 (hbγ i),
      R.complexCartanForm_grade_eq_of_imaginary _ _ (him i X₀), hgrade]
  have hline (i : Fin B.n) (hi : 0 ≤ grade i) : d (b i) x ∈ ℂ ∙ x := by
    rw [hb]
    rcases hi.eq_or_lt with hg | hg
    · obtain ⟨Y, hY⟩ := e.surjective ⟨B.b i.rev, (B.zero _ hg.symm).1⟩
      have he : (e Y : K) = B.b i.rev := congrArg Subtype.val hY
      rw [← he, hxw]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
    · rw [hxk (γ i) ((hbPos i.rev).mp hg) _ (hbRoot i.rev)]
      exact Submodule.zero_mem _
  let J := {l : List (Fin B.n) // ∀ i ∈ l, grade i < 0}
  let y (l : J) := basisWordVector b d x l.1
  let wt (l : J) : W := ν + (l.1.map γ).sum
  have hspan : Submodule.span ℂ (Set.range y) = ⊤ :=
    (cyclicLieSubmodule_eq_span_negativeWords b d x grade hmono hline).symm.trans hcyc
  have hwt (l : J) : y l ∈ R.compactCartanKWeightSpace h𝔱 d (wt l) := by
    apply (R.mem_compactCartanKWeightSpace h𝔱).mpr
    intro Y
    let Yc := R.complexCartanOne Y
    have he := basisWordVector_eigen b d x (e Yc : K) (ν Y)
      (by simpa only [Yc, R.complexCartanForm_one] using hxw Yc) (fun i => γ i Y)
      (fun i => by
        simpa only [Yc, R.complexCartanForm_one] using
          R.lie_kAlgebra_eq_complexCartanForm h𝔱 (hbγ i) Yc) l.1
    let f : W →ₗ[ℝ] ℂ := LinearMap.applyₗ Y
    change d (e Yc) (y l) = f (wt l) • y l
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
  have hupper (Y : 𝔱) (hY : ∀ α ∈ R.compactPositiveRoots Δ, 0 ≤ (α Y).im)
      (μ : W) (hμ : μ ∈ R.compactCartanKWeights h𝔱 d) : (μ Y).im ≤ (ν Y).im := by
    obtain ⟨w, hw, hw₀⟩ := (R.mem_compactCartanKWeights h𝔱).mp hμ
    let T := d (R.compactCartanGradingElement h𝔱 Y)
    let Q := {a : ℂ | a.re ≤ (ν Y).im}
    have hwe : w ∈ T.eigenspace (R.complexCartanForm μ (-Complex.I • R.complexCartanOne Y)) :=
      Module.End.mem_eigenspace_iff.mpr ((R.mem_compactCartanKWeightSpace_iff_complex h𝔱).mp hw _)
    have hp := eigenvalue_mem_of_spanning hspan (P := Q) (T := T) ?_ hwe hw₀
    · change (R.complexCartanForm μ (-Complex.I • R.complexCartanOne Y)).re ≤ _ at hp
      rwa [R.complexCartanForm_grade_re] at hp
    · rintro _ ⟨l, rfl⟩ _
      refine ⟨R.complexCartanForm (wt l) (-Complex.I • R.complexCartanOne Y), ?_,
        Module.End.mem_eigenspace_iff.mpr ((R.mem_compactCartanKWeightSpace_iff_complex h𝔱).mp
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
  have hsquare (μ : W) (hμ : μ ∈ R.compactCartanKWeights h𝔱 d)
      (hμim : ∀ Y : 𝔱, (μ Y).re = 0) : q μ μ ≤ q ν ν := by
    have hupper₀ : ∀ η ∈ R.compactCartanKWeights h𝔱 d, (η X₀).im ≤ (ν X₀).im :=
      hupper X₀ fun _ h => (hΔeq ▸ h.1).2.le
    obtain ⟨τ, hτ, hτdom, hτnorm⟩ :=
      exists_dominant_of_compactCartanKWeights R hI h𝔱 hΔ X₀ hΔeq _ hupper₀
        (fun α hs η hη hηim hneg => by
          obtain ⟨E, F, hE, hF, ht, hloc⟩ := hnil α hs
          exact R.compactCartanReflectWeight_mem_kWeights_of_neg h𝔱 hs.1.2.1 hη hηim hE hF ht
            (fun v => (hloc v).1) (fun v => (hloc v).2) hneg) hμ hμim
    have hval (η : W) : (η (R.corootVector 𝔱 τ)).im = q η τ :=
      (R.compactCartanWeightPairing_eq_rootPairing 𝔱 h𝔱 η τ).symm
    have hsym (η σ : W) : q η σ = q σ η := R.compactCartanWeightPairing_comm 𝔱 h𝔱 η σ
    have hpos (α : W) (hα : α ∈ R.compactPositiveRoots Δ) :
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
      have hμ := (R.mem_compactCartanKWeights h𝔱).mpr ⟨y l, hwt l, hnz⟩
      refine ⟨R.complexCartanForm (wt l) X, ?_,
        Module.End.mem_eigenspace_iff.mpr ((R.mem_compactCartanKWeightSpace_iff_complex h𝔱).mp
          (hwt l) X)⟩
      change lower ≤ (R.complexCartanForm (wt l) X).re
      rw [R.complexCartanForm_grade_re]
      exact im_eval_lower_of_weightPairing_le R h𝔱 (hsquare _ hμ (hwtim l)) X₀
  exact finiteDimensional_of_cyclic_highestWeight_of_bounded b d x Z
    (R.complexCartanForm ν X) (hxw X) grade hmono hbracket hline hcyc lower hbound

/-- A dominant analytically integral compact weight for a connected group
occurs as the highest weight of a finite-dimensional compact Lie algebra module. -/
theorem exists_finiteDimensional_compactCartanHighestWeightModule [ConnectedSpace G]
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {ν : W} (hν : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : FiniteDimensional ℂ M)
      (d : K →ₗ⁅ℂ⁆ Module.End ℂ M) (x : M), x ≠ 0 ∧
      x ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ d ν := by
  obtain ⟨M, _, _, d, x, hx₀, hx, hcyc, hnil⟩ :=
    R.exists_integrable_compactCartanHighestWeightModule h𝔱 hΔ hν
  exact ⟨M, inferInstance, inferInstance, R.finiteDimensional_of_cyclic_compactCartanHighestWeight
    R.isInnerType_of_connectedSpace h𝔱 hΔ (R.re_eq_zero_of_isAnalyticallyIntegral h𝔱 hν.2)
    hx hcyc hnil, d, x, hx₀, hx⟩

end Langlands.RealReductive.RealReductiveGroup
