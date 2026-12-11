import Langlands.Representation.Archimedean.CoverOrbitBasisDerivative
import Langlands.Representation.Archimedean.CoverSchwartzLeftTranslation

/-! # Bounds for translated Schwartz derivatives in a finite Lie basis -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Function Langlands.RealReductive MeasureTheory Filter

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local notation "Dir" => R.lieAlgebra ⊕ R.lieAlgebra

variable {d : ℕ} (b : Module.Basis (Fin d) ℝ R.lieAlgebra)

local notation "J" => coverOrbitBasisDirection R b
local notation "c" => coverOrbitBasisCoefficient R b
local notation "basisDir" => Sum.map b b

/-- The finite set of mixed words of length `n` from the left and right copies
of a real Lie basis. -/
def coverOrbitBasisWords (n : ℕ) : Finset (List Dir) := by
  classical
  exact Nat.rec {[]} (fun _ words =>
    (Finset.univ : Finset (Fin d ⊕ Fin d)).biUnion fun j =>
      words.image (List.cons (basisDir j))) n

private theorem mem_coverOrbitBasisWords_map (l : List (Fin d ⊕ Fin d)) :
    l.map basisDir ∈ coverOrbitBasisWords R b l.length := by
  classical
  induction l with
  | nil => simp [coverOrbitBasisWords]
  | cons j l ih =>
      change basisDir j :: l.map basisDir ∈
        (Finset.univ : Finset (Fin d ⊕ Fin d)).biUnion fun k =>
          (coverOrbitBasisWords R b l.length).image (List.cons (basisDir k))
      exact Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨l.map basisDir, ih, rfl⟩⟩

private theorem norm_le_of_basisWord_bounds {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : List Dir → V) (hexpand : ∀ l i w,
      D (l ++ i :: w) = ∑ j, c i j • D (l ++ J i j :: w))
    (w : List Dir) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hcoeff : ∀ i ∈ w, ∑ j, ‖c i j‖ ≤ C)
    (basisPrefix : List (Fin d ⊕ Fin d))
    (hbound : ∀ v ∈ coverOrbitBasisWords R b (basisPrefix.length + w.length), ‖D v‖ ≤ M) :
    ‖D (basisPrefix.map basisDir ++ w)‖ ≤ C ^ w.length * M := by
  induction w generalizing basisPrefix with
  | nil =>
      simpa only [List.append_nil, List.length_nil, add_zero, pow_zero, one_mul] using
        hbound _ (by simpa only [List.length_nil, add_zero] using mem_coverOrbitBasisWords_map R b basisPrefix)
  | cons i w ih =>
      rw [hexpand]
      have hterm (j : Fin d) : ‖D (basisPrefix.map basisDir ++ J i j :: w)‖ ≤ C ^ w.length * M := by
        let k : Fin d ⊕ Fin d := i.elim (fun _ => Sum.inl j) (fun _ => Sum.inr j)
        have hk : basisDir k = J i j := by cases i <;> rfl
        have hlength : (basisPrefix ++ [k]).length + w.length = basisPrefix.length + (i :: w).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        have hext := ih (fun i' hi' => hcoeff i' (List.mem_cons_of_mem _ hi'))
          (basisPrefix ++ [k]) (by rw [hlength]; exact hbound)
        simpa only [List.map_append, List.map_cons, List.map_nil, hk, List.append_assoc,
          List.singleton_append] using hext
      calc
        ‖∑ j, c i j • D (basisPrefix.map basisDir ++ J i j :: w)‖
            ≤ ∑ j, ‖c i j • D (basisPrefix.map basisDir ++ J i j :: w)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ j, ‖c i j‖ * (C ^ w.length * M) := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hterm j) (norm_nonneg _)
        _ ≤ C ^ (i :: w).length * M := by
          rw [← Finset.sum_mul, List.length_cons, pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_right (hcoeff i (List.mem_cons_self ..))
            (mul_nonneg (pow_nonneg hC _) hM)

private theorem norm_le_sum_basisWord_bounds {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : List Dir → V) (hexpand : ∀ l i w,
      D (l ++ i :: w) = ∑ j, c i j • D (l ++ J i j :: w))
    (w : List Dir) {C : ℝ} (hC : 0 ≤ C) (hcoeff : ∀ i ∈ w, ∑ j, ‖c i j‖ ≤ C) :
    ‖D w‖ ≤ C ^ w.length * ∑ v ∈ coverOrbitBasisWords R b w.length, ‖D v‖ :=
  norm_le_of_basisWord_bounds R b D hexpand w hC (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    hcoeff [] fun v hv => Finset.single_le_sum (fun _ _ => norm_nonneg _)
      (by simpa only [List.length_nil, zero_add] using hv)

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) [MeasurableSpace E] (μ : Measure E)

local notation "A" => coverAlgebraicScale R p
local notation "Γ" => coverLeftRightOneParameter R p
local notation "S" => CoverSchwartzSpace R p μ
local notation "O" => coverSchwartzOrbitDerivative R p μ
local notation "L" => coverSchwartzDerivativeCLM R p μ

include hp in
/-- The basis expansion holds in any slot of a canonical Schwartz word. -/
theorem coverSchwartzOrbitDerivative_append_basis (f : S)
    (l : List Dir) (i : Dir) (w : List Dir) (z : E × E) :
    O f (l ++ i :: w) z = ∑ j, c i j • O f (l ++ J i j :: w) z := by
  induction l generalizing z with
  | nil => exact coverSchwartzOrbitDerivative_cons_basis R p hp μ b f i w z
  | cons X l ih =>
      obtain ⟨_, hd, _⟩ := coverSchwartzOrbitDerivative_spec R p μ f
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hd X (l ++ J i j :: w) z).const_smul (c i j)
      simp only [List.cons_append]
      exact (hd X (l ++ i :: w) z).unique
        (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ih _))

include hp in
/-- The same expansion holds in a weighted `L¹` coordinate. -/
theorem coverSchwartzDerivative_append_basis (f : S) (l : List Dir) (i : Dir)
    (w : List Dir) (m : ℕ) :
    L (l ++ i :: w) m f = ∑ j, c i j • L (l ++ J i j :: w) m f := by
  have hcoe (v : List Dir) : (L v m f : E → ℂ) =ᵐ[μ] coverWeightedDerivative R p m (O f v) :=
    MemLp.coeFn_toLp ((coverSchwartzOrbitDerivative_spec R p μ f).2.2 v m)
  have hsmul (j : Fin d) :
      ((c i j • L (l ++ J i j :: w) m f : Lp ℂ 1 μ) : E → ℂ) =ᵐ[μ]
        fun g => c i j • coverWeightedDerivative R p m (O f (l ++ J i j :: w)) g :=
    (Lp.coeFn_smul (c i j) _).trans ((hcoe _).mono fun g hg => congrArg (c i j • ·) hg)
  apply Lp.ext
  filter_upwards [hcoe (l ++ i :: w), Lp.coeFn_fun_finsetSum Finset.univ
    (fun j => c i j • L (l ++ J i j :: w) m f), eventually_countable_forall.mpr hsmul]
    with g h₁ h₂ h₃
  simp only [h₁, h₂, h₃]
  change (A g : ℂ) ^ m * O f (l ++ i :: w) (1, g) =
    ∑ j, c i j • ((A g : ℂ) ^ m * O f (l ++ J i j :: w) (1, g))
  rw [coverSchwartzOrbitDerivative_append_basis R b p hp μ f l i w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Algebra.mul_smul_comm _ _ _

omit [TopologicalSpace E] [IsTopologicalGroup E] [MeasurableSpace E] in
/-- The inverse adjoint costs at most two powers of the algebraic scale. -/
theorem norm_adjoint_cover_le (a : E) (X : R.lieAlgebra) :
    ‖R.adjoint (p a⁻¹) X‖ ≤ A a ^ 2 * ‖X‖ := by
  let u := R.toUnits (p a)
  have hu : ‖(u : 𝔸)‖ ≤ A a := (le_max_left _ _).trans (le_max_right _ _)
  have hu' : ‖(↑u⁻¹ : 𝔸)‖ ≤ A a := (le_max_right _ _).trans (le_max_right _ _)
  have hA : 0 ≤ A a := zero_le_one.trans (one_le_coverAlgebraicScale R p a)
  change ‖((R.adjoint (p a⁻¹) X : R.lieAlgebra) : 𝔸)‖ ≤ A a ^ 2 * ‖(X : 𝔸)‖
  rw [R.coe_adjoint_apply, map_inv, map_inv, inv_inv]
  change ‖(↑u⁻¹ : 𝔸) * (X : 𝔸) * (u : 𝔸)‖ ≤ _
  calc
    _ ≤ ‖(↑u⁻¹ : 𝔸) * (X : 𝔸)‖ * ‖(u : 𝔸)‖ := norm_mul_le _ _
    _ ≤ (A a * ‖(X : 𝔸)‖) * A a :=
      mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hu' (norm_nonneg _)))
        hu (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))
    _ = _ := by ring

omit [TopologicalSpace E] [IsTopologicalGroup E] [MeasurableSpace E] in
private theorem exists_coverTranslateDirection_basis_bound (w : List Dir) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a i, i ∈ w → ∑ j, ‖c (coverLeftTranslateDirection R p a i) j‖ ≤ C * A a ^ 2 := by
  let coordinate (j : Fin d) : R.lieAlgebra →L[ℝ] ℝ := (b.coord j).toContinuousLinearMap
  let directionNorm (i : Dir) : ℝ := i.elim norm norm
  let C := (w.map fun i => (∑ j, ‖coordinate j‖) * directionNorm i).sum
  have hnonneg (r : ℝ) (hr : r ∈ w.map fun i => (∑ j, ‖coordinate j‖) * directionNorm i) :
      0 ≤ r := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    exact mul_nonneg (Finset.sum_nonneg fun j _ => (coordinate j).opNorm_nonneg)
      (by cases i <;> exact norm_nonneg _)
  have hsum : ∀ i ∈ w, (∑ j, ‖coordinate j‖) * directionNorm i ≤ C := by
    intro i hi
    exact List.single_le_sum hnonneg _ (List.mem_map_of_mem hi)
  refine ⟨C, List.sum_nonneg hnonneg, fun a i hi => ?_⟩
  have hA : 1 ≤ A a := one_le_coverAlgebraicScale R p a
  have hA₂ : 1 ≤ A a ^ 2 := one_le_pow₀ hA
  have hn : directionNorm (coverLeftTranslateDirection R p a i) ≤ directionNorm i * A a ^ 2 := by
    cases i with
    | inl X => simpa only [directionNorm, coverLeftTranslateDirection, Sum.map_inl, Sum.elim_inl,
        mul_comm] using norm_adjoint_cover_le R p a X
    | inr X => exact le_mul_of_one_le_right (norm_nonneg X) hA₂
  calc
    ∑ j, ‖c (coverLeftTranslateDirection R p a i) j‖
        ≤ ∑ j, ‖coordinate j‖ * (directionNorm i * A a ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (coordinate j).opNorm_nonneg)
      generalize coverLeftTranslateDirection R p a i = k
      cases k <;> exact (coordinate j).le_opNorm _
    _ = ((∑ j, ‖coordinate j‖) * directionNorm i) * A a ^ 2 := by
      rw [← Finset.sum_mul, mul_assoc]
    _ ≤ C * A a ^ 2 := mul_le_mul_of_nonneg_right (hsum i hi) (zero_le_one.trans hA₂)

variable [BorelSpace E] [MeasurableMul E] [μ.IsMulLeftInvariant]

include hp in
/-- Bounds on one translated word in terms of a finite set of untranslated words
of the same length. Each direction costs two powers of the algebraic scale, and
the weighted `L¹` coordinate costs the additional weight exponent. -/
theorem exists_coverSchwartzLeftTranslate_basis_bounds (w : List Dir) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a (f : S),
      (∀ z, ‖O (coverSchwartzLeftTranslate R p hp μ a f) w z‖ ≤
        C * A a ^ (2 * w.length) *
          ∑ v ∈ coverOrbitBasisWords R b w.length, ‖O f v (z.1 * a, z.2)‖) ∧
      ∀ m, ‖L w m (coverSchwartzLeftTranslate R p hp μ a f)‖ ≤
        C * A a ^ (2 * w.length + m) *
          ∑ v ∈ coverOrbitBasisWords R b w.length, ‖L v m f‖ := by
  classical
  obtain ⟨D, hD, hcoeff⟩ := exists_coverTranslateDirection_basis_bound R b p w
  refine ⟨D ^ w.length, pow_nonneg hD _, fun a f => ?_⟩
  let v := w.map (coverLeftTranslateDirection R p a)
  have hv : v.length = w.length := List.length_map _
  have hA : 0 ≤ A a := zero_le_one.trans (one_le_coverAlgebraicScale R p a)
  have hcoeff' (i : Dir) (hi : i ∈ v) : ∑ j, ‖c i j‖ ≤ D * A a ^ 2 := by
    obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi
    exact hcoeff a i' hi'
  have hD' : 0 ≤ D * A a ^ 2 := mul_nonneg hD (pow_nonneg hA _)
  have hpow : (D * A a ^ 2) ^ v.length = D ^ w.length * A a ^ (2 * w.length) := by
    rw [hv, mul_pow, pow_mul]
  constructor
  · intro z
    rw [coverSchwartzOrbitDerivative_leftTranslate]
    have h := norm_le_sum_basisWord_bounds R b (fun w' => O f w' (z.1 * a, z.2))
      (fun l i w' => coverSchwartzOrbitDerivative_append_basis R b p hp μ f l i w' _)
      v hD' hcoeff'
    rwa [hpow, hv] at h
  · intro m
    have h := norm_le_sum_basisWord_bounds R b (fun w' => L w' m f)
      (fun l i w' => coverSchwartzDerivative_append_basis R b p hp μ f l i w' m)
      v hD' hcoeff'
    rw [hpow, hv] at h
    calc
      _ ≤ A a ^ m * ‖L v m f‖ := norm_coverSchwartzDerivative_leftTranslate_le R p hp μ a f w m
      _ ≤ A a ^ m * (D ^ w.length * A a ^ (2 * w.length) *
          ∑ v' ∈ coverOrbitBasisWords R b w.length, ‖L v' m f‖) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hA _)
      _ = _ := by rw [pow_add]; ring

end Langlands.Archimedean
