import Langlands.Covering.MetaplecticInducedDerivativeExpansion

/-! # Growth and centre finiteness of induced Levi functions -/

noncomputable section

open Langlands.GeneralLinear Langlands.Global Langlands.Global.ArchimedeanGL

universe u v

namespace Langlands.Covering.GenuineAutomorphic

section Products

variable {M I : Type*} [Fintype I] {G : I → Type*}

private def heightBounded (H : M → ℝ) (d : ℕ) : Submodule ℂ (M → ℂ) where
  carrier := {f | ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖f m‖ ≤ C * H m ^ d}
  zero_mem' := ⟨0, le_rfl, fun m => by simp⟩
  add_mem' := by
    rintro f g ⟨C, hC, hf⟩ ⟨D, hD, hg⟩
    refine ⟨C + D, add_nonneg hC hD, fun m => ?_⟩
    calc
      ‖(f + g) m‖ ≤ ‖f m‖ + ‖g m‖ := norm_add_le _ _
      _ ≤ C * H m ^ d + D * H m ^ d := add_le_add (hf m) (hg m)
      _ = (C + D) * H m ^ d := (add_mul _ _ _).symm
  smul_mem' := by
    rintro a f ⟨C, hC, hf⟩
    refine ⟨‖a‖ * C, mul_nonneg (norm_nonneg a) hC, fun m => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf m) (norm_nonneg _)

private def weightedProduct (a : M → ℂ) (x : ∀ i, M → G i) :
    MultilinearMap ℂ (fun i => G i → ℂ) (M → ℂ) :=
  (LinearMap.mul ℂ (M → ℂ) a).compMultilinearMap
    ((MultilinearMap.mkPiAlgebra ℂ I (M → ℂ)).compLinearMap
      (fun i => LinearMap.funLeft ℂ ℂ (x i)))

@[simp]
private theorem weightedProduct_apply (a : M → ℂ) (x : ∀ i, M → G i) (f : ∀ i, G i → ℂ) (m : M) :
    weightedProduct a x f m = a m * ∏ i, f i (x i m) := by
  simp [weightedProduct, Finset.prod_apply]

private theorem weightedProduct_mem_heightBounded
    {H : M → ℝ} (hH : ∀ m, 1 ≤ H m) {d : I → ℕ} {e : ℕ} (he : ∑ i, d i ≤ e)
    {a : M → ℂ} {A : ℝ} (hA : 0 ≤ A) (ha : ∀ m, ‖a m‖ ≤ A)
    {x : ∀ i, M → G i} {f : ∀ i, G i → ℂ}
    (hf : ∀ i, f i ∘ x i ∈ heightBounded H (d i)) :
    weightedProduct a x f ∈ heightBounded H e := by
  classical
  choose C hC hC' using hf
  refine ⟨A * ∏ i, C i, mul_nonneg hA (Finset.prod_nonneg fun i _ => hC i), fun m => ?_⟩
  have hprod :
      (∏ i, ‖f i (x i m)‖) ≤ (∏ i, C i) * H m ^ e := calc
    (∏ i, ‖f i (x i m)‖) ≤ ∏ i, C i * H m ^ d i :=
      Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hC' i m)
    _ = (∏ i, C i) * H m ^ ∑ i, d i := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ ≤ (∏ i, C i) * H m ^ e :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hH m) he)
        (Finset.prod_nonneg fun i _ => hC i)
  rw [weightedProduct_apply, norm_mul, norm_prod, mul_assoc]
  exact mul_le_mul (ha m) hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hA

private theorem finiteDimensional_span_range_multilinear {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, FiniteDimensional ℂ (W i)]
    [AddCommGroup M] [Module ℂ M] (F : MultilinearMap ℂ W M) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range F)) := by
  classical
  let b (i : I) := Module.finBasis ℂ (W i)
  let S := Submodule.span ℂ (Set.range fun a : ∀ i, Fin (Module.finrank ℂ (W i)) =>
    F (fun i => b i (a i)))
  let _ : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  apply Submodule.finiteDimensional_of_le (S₂ := S)
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  rw [show w = (fun i => ∑ j, (b i).repr (w i) j • b i j) from
    funext fun i => ((b i).sum_repr (w i)).symm]
  rw [F.map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [F.map_smul_univ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))

end Products

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {B : BlockShape r} {n : ℕ}
  {s : RationalGL K r →* E} {hs : p.comp s = AdelicGL.rational K r}
  {V : ∀ i : Fin B.length, Submodule ℂ (coveredBlock p B i → ℂ)}

local notation "M" => coveredLevi p B
local notation "Hᵢ" => fun i => coveredBlockRationalPowerSubgroup p B n s hs i
local notation "prodH" => coveredBlockProduct p B n s hs

private def derivativeBy (φ : M → ℂ) : EnvelopingAlgebra K r →ₗ[ℂ] (M → ℂ) where
  toFun D := envelopingDerivative (coveredLeviProjection p B) D φ
  map_add' D D' := by
    classical
    funext m
    change envelopingDerivative (coveredLeviProjection p B) (D + D') φ m =
      envelopingDerivative (coveredLeviProjection p B) D φ m +
        envelopingDerivative (coveredLeviProjection p B) D' φ m
    unfold envelopingDerivative
    by_cases h : ∃ f : SmoothFunctions K r, IsArchimedeanSlice (coveredLeviProjection p B) φ m f.val
    · simp only [h, ↓reduceDIte, map_add]
      rfl
    · simp only [h, ↓reduceDIte, add_zero]
  map_smul' c D := by
    classical
    funext m
    change envelopingDerivative (coveredLeviProjection p B) (c • D) φ m =
      c * envelopingDerivative (coveredLeviProjection p B) D φ m
    unfold envelopingDerivative
    by_cases h : ∃ f : SmoothFunctions K r, IsArchimedeanSlice (coveredLeviProjection p B) φ m f.val
    · simp only [h, ↓reduceDIte, map_smul]
      rfl
    · simp only [h, ↓reduceDIte, mul_zero]

set_option maxHeartbeats 1200000 in
/-- Uniform moderate growth and centre finiteness pass from the block spaces to the
induced functions on the Levi cover. -/
theorem inducedLevi_centerFinite_uniformModerateGrowth [IsTopologicalGroup E]
    (hr : 0 < r) (hn : 0 < n) (hp : IsLocalHomeomorph p) (hps : Function.Surjective p)
    (hmul : ∀ h h' : ∀ i, Hᵢ i, prodH (h * h') = prodH h * prodH h')
    (hsurj : Function.Surjective prodH)
    (hVs : ∀ i (g : V i), IsArchimedeanSmooth (coveredBlockProjection p B i) g.val)
    (hVz : ∀ i (g : V i), IsCenterFinite (coveredBlockProjection p B i) g.val)
    (hVg : ∀ i (g : V i), HasUniformModerateGrowth (coveredBlockProjection p B i) g.val)
    {φ : M → ℂ} (hφ : φ ∈ metaplecticInducedFunctions p B n s hs V) :
    IsLeviCenterFinite p B φ ∧ HasLeviUniformModerateGrowth p B φ := by
  classical
  obtain ⟨C, T, t, c, x, hC, hx, hExp⟩ :=
    exists_inducedDerivativeExpansion hr hn hp hps hmul hsurj hVs hφ
  let J (q : T) := (c q).support
  let a (q : T) (j : J q) (m : M) : ℂ := if t m = q then c q j.val else 0
  let P (q : T) (j : J q) := weightedProduct (a q j) x
  let L := derivativeBy φ
  have hEval (D : ∀ i, EnvelopingAlgebra K (B.size i)) :
      L (orderedBlockEnveloping B D) =
        ∑ q : T, ∑ j : J q, P q j (fun i =>
          envelopingDerivative (coveredBlockProjection p B i) (D i) (j.val i).val) := by
    funext m
    change envelopingDerivative (coveredLeviProjection p B) (orderedBlockEnveloping B D) φ m = _
    rw [Finset.sum_apply, Finset.sum_eq_single (t m)]
    · simpa only [Finset.sum_apply, P, weightedProduct_apply, a, ite_true] using hExp D m
    · intro q _ hq
      simp [P, a, Ne.symm hq]
    · simp
  constructor
  · let W (q : T) (j : J q) (i : Fin B.length) := Submodule.span ℂ
      (Set.range fun z : EnvelopingCenter K (B.size i) =>
        envelopingDerivative (coveredBlockProjection p B i) (centerInclusion K (B.size i) z)
          (j.val i).val)
    let F (q : T) (j : J q) := (P q j).compLinearMap (fun i => (W q j i).subtype)
    let S := ⨆ (q : T) (j : J q), Submodule.span ℂ (Set.range (F q j))
    have hF (q : T) (j : J q) : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (F q j))) := by
      let _ : ∀ i, FiniteDimensional ℂ (W q j i) := fun i => hVz i (j.val i)
      exact finiteDimensional_span_range_multilinear (F q j)
    let _ : FiniteDimensional ℂ S := by
      dsimp only [S]
      infer_instance
    apply Submodule.finiteDimensional_of_le (S₂ := S)
    apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    change leviCenterInclusion K B z ∈ S.comap L
    refine (Submodule.span_le.mpr ?_) (leviCenterInclusion_mem_span_orderedBlockEnveloping K B z)
    rintro _ ⟨D, rfl⟩
    change L (orderedBlockEnveloping B (fun i => (D i).val)) ∈ S
    rw [hEval]
    refine Submodule.sum_mem _ fun q _ => Submodule.sum_mem _ fun j _ => ?_
    apply (le_iSup_of_le q (le_iSup_of_le j le_rfl) : Submodule.span ℂ (Set.range (F q j)) ≤ S)
    refine Submodule.subset_span ⟨fun i => ⟨_, Set.mem_range_self (D i) |> Submodule.subset_span⟩, ?_⟩
    rfl
  · let Ht (m : M) := AdelicMatrixHeight.height K r (coveredLeviProjection p B m)
    have hH (m : M) : 1 ≤ Ht m := AdelicMatrixHeight.one_le_height K r hr _
    choose d hd using hVg
    let e := Finset.univ.sup (fun q : Σ q : T, J q => ∑ i, d i (q.2.val i))
    refine ⟨e, fun D hD => ?_⟩
    change D ∈ (heightBounded Ht e).comap L
    refine (Submodule.span_le.mpr ?_) (mem_span_orderedBlockEnveloping K B hD)
    rintro _ ⟨D', rfl⟩
    change L (orderedBlockEnveloping B D') ∈ heightBounded Ht e
    rw [hEval]
    refine Submodule.sum_mem _ fun q _ => Submodule.sum_mem _ fun j _ => ?_
    have he : (∑ i, d i (j.val i)) ≤ e :=
      Finset.le_sup (f := fun q : Σ q : T, J q => ∑ i, d i (q.2.val i))
        (Finset.mem_univ ⟨q, j⟩)
    have ha (m : M) : ‖a q j m‖ ≤ ‖c q j.val‖ := by
      simp only [a]
      split
      · exact le_rfl
      · simpa only [norm_zero] using norm_nonneg (c q j.val)
    refine weightedProduct_mem_heightBounded hH he (norm_nonneg _) ha (fun i => ?_)
    obtain ⟨A, hA, hg⟩ := hd i (j.val i) (D' i)
    refine ⟨A * C ^ d i (j.val i), mul_nonneg hA (pow_nonneg hC _), fun m => ?_⟩
    refine (hg (x i m)).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (AdelicMatrixHeight.one_le_height K (B.size i) (B.positive i) _))
      (hx m i) _) hA

end Langlands.Covering.GenuineAutomorphic
