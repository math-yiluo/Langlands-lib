import Langlands.Endoscopy.GenericIntertwining.ArchimedeanHeightWords
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMovingPairing
import Langlands.Analysis.CompactCoordinateHolomorphy

/-! # Compact derivatives of a translated flat section -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Metric

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "γ" => R.coverOneParameter (MonoidHom.id G)

/-- Holomorphy in compact supremum norm and polynomial growth with exponent
independent of the input index. The second group argument is restricted to the compact. -/
structure CompactWordEstimate (R : RealReductiveGroup 𝔸 G) (F : ι → G → ℂ → G → V) : Prop where
  hol : ∀ i g, ∃ A : ℂ → C(R.maximalCompact, V), DifferentiableOn ℂ A (ball 0 2) ∧
    ∀ z k, A z k = F i g z k
  bound : ∃ m : ℕ, ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G, ∀ z ∈ ball (0 : ℂ) 2,
    ∀ k : R.maximalCompact, ‖F i g z k‖ ≤ R.algebraicScale g ^ m * C

namespace CompactWordEstimate

variable {F H : ι → G → ℂ → G → V} {a : ι → G → ℂ → G → ℂ}

theorem add (hf : CompactWordEstimate R F) (hh : CompactWordEstimate R H) :
    CompactWordEstimate R (fun i g z k => F i g z k + H i g z k) := by
  constructor
  · intro i g
    obtain ⟨A, hA, eA⟩ := hf.hol i g
    obtain ⟨B, hB, eB⟩ := hh.hol i g
    exact ⟨A+B, hA.add hB, fun z k => congrArg₂ (· + ·) (eA z k) (eB z k)⟩
  obtain ⟨m, hm⟩ := hf.bound
  obtain ⟨n, hn⟩ := hh.bound
  refine ⟨max m n, fun i => ?_⟩
  obtain ⟨C, hC, hc⟩ := hm i
  obtain ⟨D, hD, hd⟩ := hn i
  refine ⟨C + D, add_nonneg hC hD, fun g z hz k => ?_⟩
  rw [mul_add]
  exact (norm_add_le _ _).trans (add_le_add ((hc g z hz k).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (R.one_le_algebraicScale _) (le_max_left _ _)) hC))
    ((hd g z hz k).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (R.one_le_algebraicScale _) (le_max_right _ _)) hD)))

private theorem bilinear {K : Type*} [TopologicalSpace K] [CompactSpace K] :
    IsBoundedBilinearMap ℂ (fun t : C(K, ℂ) × C(K, V) => t.1 • t.2) := by
  constructor
  · intro f g x; ext k; exact add_smul (f k) (g k) (x k)
  · intro c f x; ext k; exact mul_smul c (f k) (x k)
  · intro f x y; ext k; exact smul_add (f k) (x k) (y k)
  · intro c f x; ext k; exact smul_comm (f k) c (x k)
  · refine ⟨1, one_pos, fun f x => ?_⟩
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr (fun k => ?_)
    change ‖f k • x k‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (f.norm_coe_le_norm _) (x.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)

theorem smul (ha : CompactWordEstimate R a) (hf : CompactWordEstimate R F) :
    CompactWordEstimate R (fun i g z k => a i g z k • F i g z k) := by
  constructor
  · intro i g
    obtain ⟨A, hA, eA⟩ := ha.hol i g
    obtain ⟨B, hB, eB⟩ := hf.hol i g
    refine ⟨fun z => A z • B z, bilinear.differentiable.comp_differentiableOn (hA.prodMk hB), ?_⟩
    intro z k
    change A z k • B z k = _
    rw [eA, eB]
  obtain ⟨m, hm⟩ := ha.bound
  obtain ⟨n, hn⟩ := hf.bound
  refine ⟨m + n, fun i => ?_⟩
  obtain ⟨C, hC, hc⟩ := hm i
  obtain ⟨D, hD, hd⟩ := hn i
  refine ⟨C * D, mul_nonneg hC hD, fun g z hz k => ?_⟩
  rw [norm_smul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hc g z hz k) (hd g z hz k) (norm_nonneg _) ((norm_nonneg _).trans (hc g z hz k))

private theorem sum {J : Type*} (s : List J) (f : J → ι → G → ℂ → G → V)
    (h : ∀ j, CompactWordEstimate R (f j)) :
    CompactWordEstimate R (fun i g z k => (s.map fun j => f j i g z k).sum) := by
  induction s with
  | nil => exact ⟨fun _ _ => ⟨0, differentiableOn_const _, fun _ _ => rfl⟩,
      0, fun _ => ⟨0, le_rfl, fun _ _ _ _ => by simp⟩⟩
  | cons j s ih => simpa only [List.map_cons, List.sum_cons] using (h j).add ih

theorem word_smul (ha : ∀ i g z, IsSmoothAlong γ (a i g z))
    (hf : ∀ i g z, IsSmoothAlong γ (F i g z))
    (hc : ∀ u, CompactWordEstimate R (fun i g z => iteratedRightDerivative γ u (a i g z)))
    (hd : ∀ v, CompactWordEstimate R (fun i g z => iteratedRightDerivative γ v (F i g z)))
    (w : List ↥R.lieAlgebra) : CompactWordEstimate R (fun i g z =>
      iteratedRightDerivative γ w (fun k => a i g z k • F i g z k)) := by
  simp_rw [fun i g z => funext ((ha i g z).iteratedRightDerivative_smul (hf i g z) w)]
  exact sum (productDerivativeWords w) (fun p i g z k => iteratedRightDerivative γ p.1 (a i g z) k •
    iteratedRightDerivative γ p.2 (F i g z) k) (fun p => (hc _).smul (hd _))

private theorem scale (R : RealReductiveGroup 𝔸 G) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : G) (k : R.maximalCompact),
      R.algebraicScale k ≤ R.algebraicScale g * B ∧
      R.algebraicScale (g * k) ≤ R.algebraicScale g * B := by
  obtain ⟨B, hb⟩ := (isCompact_range (R.continuous_algebraicScale.comp
    (continuous_subtype_val : Continuous (fun k : R.maximalCompact => (k : G))))).bddAbove
  have h (k : R.maximalCompact) : R.algebraicScale k ≤ B := hb (Set.mem_range_self k)
  have hp (g) := zero_le_one.trans (R.one_le_algebraicScale g)
  have hB := (hp _).trans (h 1)
  exact ⟨B, hB, fun g k => ⟨(h k).trans (le_mul_of_one_le_left hB (R.one_le_algebraicScale _)),
    (coverAlgebraicScale_mul_le R (MonoidHom.id G) g k).trans
      (mul_le_mul_of_nonneg_left (h k) (hp g))⟩⟩

private theorem scalar {f : ℂ → G → ℂ} (h : ModerateScalar R f) (s : G → G → G)
    (hs : ∀ g, Continuous (s g)) (he : ∀ g k, s g k = k ∨ s g k = g*k) :
    CompactWordEstimate R (fun (_ : ι) g z k => f z (s g k)) := by
  constructor
  · intro i g
    let A : ℂ → C(R.maximalCompact, ℂ) := fun z => ⟨fun k => f z (s g k),
      h.cont.comp (continuous_const.prodMk ((hs g).comp continuous_subtype_val))⟩
    have hA : Continuous A := ContinuousMap.continuous_of_continuous_uncurry A
      (h.cont.comp (continuous_fst.prodMk ((hs g).comp (continuous_subtype_val.comp continuous_snd))))
    exact ⟨A, Langlands.Analysis.differentiableOn_continuousMap_of_apply _ isOpen_ball A
      hA.continuousOn (fun k => (h.diff _).differentiableOn), fun _ _ => rfl⟩
  obtain ⟨m, C, hC, hb⟩ := h.bound
  obtain ⟨B, hB, h⟩ := scale R
  refine ⟨m, fun _ => ⟨B ^ m * C, by positivity, fun g z hz k => (hb _ z hz).trans ?_⟩⟩
  have hu : R.algebraicScale (s g k) ≤ R.algebraicScale g * B := by
    rcases he g k with e | e <;> rw [e]
    · exact (h g k).1
    · exact (h g k).2
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (zero_le_one.trans (R.one_le_algebraicScale _)) hu _) hC

private theorem fixed {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
    (hu : σ.IsUnitary) (x : P.ComplexDual) (w : List ↥R.lieAlgebra) :
    CompactWordEstimate R (fun (F : P.normalizedInductionSmooth σ x) g (_ : ℂ) k =>
      iteratedRightDerivative γ w F.val (g*k)) := by
  constructor
  · intro F g
    obtain ⟨D, h₀, hc, hd⟩ := F.property.1
    rw [iteratedRightDerivative_eq_witness γ D h₀ hd]
    exact ⟨fun _ => ⟨fun k => D w (g * k), (hc w).comp
      (continuous_const.mul continuous_subtype_val)⟩, differentiableOn_const _, fun _ _ => rfl⟩
  obtain ⟨m, hm⟩ := rightWord_growth hu x w
  obtain ⟨B, hB, h⟩ := scale R
  refine ⟨m, fun F => ?_⟩
  obtain ⟨C, hC, hb⟩ := hm F
  refine ⟨B ^ m * C, by positivity, fun g _ _ k => (hb _).trans ?_⟩
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (zero_le_one.trans (R.one_le_algebraicScale _)) (h g k).2 _) hC

private theorem smooth_translate {f : G → V} (h : IsSmoothAlong γ f) (g : G) :
    IsSmoothAlong γ (fun k => f (g*k)) := by
  obtain ⟨D, h₀, hc, hd⟩ := h
  refine ⟨fun w k => D w (g*k), by simp only [h₀],
    fun w => (hc w).comp (continuous_const.mul continuous_id), fun X w k => ?_⟩
  simpa only [mul_assoc] using hd X w (g*k)

variable {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}

private theorem twisted (hu : σ.IsUnitary) (x d : P.ComplexDual) (w : List ↥R.lieAlgebra) :
    CompactWordEstimate R (fun (F : P.normalizedInductionSmooth σ x) g z =>
      iteratedRightDerivative γ w (fun k => Complex.exp (z * d (P.iwasawaHeight (g*k))) •
        F.val (g*k))) := by
  refine word_smul
    (a := fun _ g z k => Complex.exp (z * d (P.iwasawaHeight (g*k))))
    (F := fun (F : P.normalizedInductionSmooth σ x) g _ k => F.val (g*k))
    (fun _ g z => smooth_translate (smooth_height_exp (z • d)) g)
    (fun F g _ => smooth_translate F.property.1 g) ?_ ?_ w
  · intro u
    simp_rw [fun g z => funext (rightWord_translate u
      (fun k => Complex.exp (z * d (P.iwasawaHeight k))) g)]
    exact scalar (ModerateScalar.height_word d u) (fun g k => g*k)
      (fun _ => continuous_const.mul continuous_id) (fun _ _ => Or.inr rfl)
  · intro u
    simp_rw [fun (F : P.normalizedInductionSmooth σ x) g => funext (rightWord_translate u F.val g)]
    exact fixed hu x u

theorem orbit (hu : σ.IsUnitary) (x d : P.ComplexDual) (w : List ↥R.lieAlgebra) :
    CompactWordEstimate R (fun (F : P.normalizedInductionSmooth σ x) g z =>
      iteratedRightDerivative γ w (fun k => Complex.exp (z * d (P.iwasawaHeight k)) •
        Complex.exp (z * (-d) (P.iwasawaHeight (g*k))) • F.val (g*k))) := by
  exact word_smul (a := fun _ _ z k => Complex.exp (z * d (P.iwasawaHeight k)))
    (F := fun (F : P.normalizedInductionSmooth σ x) g z k =>
      Complex.exp (z * (-d) (P.iwasawaHeight (g*k))) • F.val (g*k))
    (fun _ _ z => smooth_height_exp (z • d))
    (fun F g z => smooth_translate ((smooth_height_exp (z • (-d))).smul F.property.1) g)
    (fun u => scalar (ModerateScalar.height_word d u) (fun _ k => k)
      (fun _ => continuous_id) (fun _ _ => Or.inl rfl))
    (twisted hu x (-d)) w

theorem flatOrbit_word {p : ℂ → P.ComplexDual} (hp : ParameterLine p) (hu : σ.IsUnitary)
    (w : List ↥R.lieAlgebra) :
    ∃ m : ℕ, ∀ f : ∀ z, P.normalizedInductionSmooth σ (p z), Flat σ p f →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G,
        let W := fun z => P.smoothInductionWord σ (p 0) w (flatOrbit σ p f g z)
        DifferentiableOn ℂ W (ball 0 2) ∧
          ∀ z ∈ ball (0 : ℂ) 2, ‖W z‖ ≤ R.algebraicScale g ^ m * C := by
  obtain ⟨x, d, he⟩ := hp
  have he₁ (z) : p z - p 0 = z • d := by rw [he]; simp
  have he₂ (z) : p 0 - p z = z • (-d) := by rw [← neg_sub, he₁, smul_neg]
  have ho := orbit hu (p 0) d w
  obtain ⟨m, hm⟩ := ho.bound
  refine ⟨m, fun f hf => ?_⟩
  obtain ⟨C, hC, hb⟩ := hm (f 0)
  refine ⟨C, hC, fun g => ?_⟩
  obtain ⟨A, hA, h⟩ := ho.hol (f 0) g
  have e (z) : P.smoothInductionWord σ (p 0) w (flatOrbit σ p f g z) = A z := by
    ext k
    rw [h]
    change iteratedRightDerivative γ w (flatOrbit σ p f g z).val k = _
    congr 2
    funext y
    rw [flatOrbit, flatTransport_apply, Ind, ParabolicPair.normalizedInductionTranslation_apply,
      inv_inv, hf.eq_flatTransport 0 z, flatTransport_apply, he₁, he₂]
    rfl
  refine ⟨hA.congr (fun z _ => e z), fun z hz => ?_⟩
  simp only [e]
  refine (ContinuousMap.norm_le _ (mul_nonneg (pow_nonneg
    (zero_le_one.trans (R.one_le_algebraicScale _)) _) hC)).mpr (fun k => ?_)
  rw [h]
  exact hb g z hz k

end CompactWordEstimate

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
