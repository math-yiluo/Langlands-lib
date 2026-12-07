import Langlands.Representation.NormalizedIntertwining.Archimedean.CharacterBlockInduction

/-!
# Flat sections of inductions of character blocks

A flat weight is a family of smooth functions `h_t` on `GL_N(F)`, indexed by
`t ∈ ℂ^m`, with `h_t(u m k) = ∏_i |det m_i|_F^{t_i}` for `u` in the unipotent radical of the
standard upper block parabolic, `m` in its block Levi and `k ∈ K`. Multiplication by `h_t`
carries the induction `I(π, s)` of character blocks into `I(π, s + t)` without changing compact
pictures. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

namespace FlatSection

variable (B) in
/-- The character `m ↦ ∏_i |det m_i|_F^{t_i}` of the block Levi. -/
def leviPower (t : Fin B.length → ℂ) (m : B.Levi F) : ℂ :=
  ∏ i, (Shahidi.complexPower (normalizedDeterminantAbs F (B.size i)) (t i) (m i) : ℂ)

theorem leviPower_mul (t : Fin B.length → ℂ) (m a : B.Levi F) :
    leviPower B t (m * a) = leviPower B t m * leviPower B t a := by
  unfold leviPower
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg Units.val
    (map_mul (Shahidi.complexPower (normalizedDeterminantAbs F (B.size i)) (t i)) (m i) (a i))

theorem leviPower_one (t : Fin B.length → ℂ) : leviPower B t (1 : B.Levi F) = 1 := by
  unfold leviPower
  apply Finset.prod_eq_one
  intro i _
  change ((Shahidi.complexPower (normalizedDeterminantAbs F (B.size i)) (t i) 1 : ℂˣ) : ℂ) = 1
  rw [map_one, Units.val_one]

theorem leviPower_ne_zero (t : Fin B.length → ℂ) (m : B.Levi F) : leviPower B t m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _

theorem inducingCharacter_add (s t : Fin B.length → ℂ) (m : B.Levi F) :
    inducingCharacter B (s + t) m = leviPower B t m * inducingCharacter B s m := by
  unfold inducingCharacter leviPower
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Shahidi.complexPower_apply, Pi.add_apply, add_comm (s i), add_assoc]
  exact Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr
    (NNReal.coe_ne_zero.mpr (normalizedDeterminantAbs F (B.size i) (m i)).ne_zero))

theorem characterInducingMultiplier_add
    (χ : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F →* ℂˣ)
    (s t : Fin B.length → ℂ) (m : B.Levi F) :
    characterInducingMultiplier χ (s + t) m = leviPower B t m * characterInducingMultiplier χ s m := by
  unfold characterInducingMultiplier
  rw [inducingCharacter_add, mul_assoc]

end FlatSection

open FlatSection

variable (F B) in
/-- A flat weight: smooth real functions `L_i` on `GL_N(F)` with
`L_i(u m k) = log |det m_i|_F` for `u` in the unipotent radical, `m` in the block Levi and
`k ∈ K`. The weight of exponent `t ∈ ℂ^m` is `h_t = exp(∑_i t_i L_i)` (`FlatWeight.toFun`). -/
structure FlatWeight where
  /-- The logarithmic weights `L_i`. -/
  L : Fin B.length → Langlands.GeneralLinear N F → ℝ
  smooth : ∀ i, ContMDiff (matrixModel F N) 𝓘(ℝ, ℝ) ∞ (L i)
  iwasawa : ∀ (i : Fin B.length) (u : B.unipotentSubgroup F) (m : B.Levi F)
    (k : unitaryCompact F N), L i (u.val * B.leviEmbedding F m * k.val) =
      Real.log (((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ≥0) : ℝ)

namespace FlatWeight

variable (h : FlatWeight F B)

/-- The weight `h_t(g) = exp(∑_i t_i L_i(g))`. -/
def toFun (t : Fin B.length → ℂ) (g : Langlands.GeneralLinear N F) : ℂ :=
  Complex.exp (∑ i, t i * (h.L i g : ℂ))

theorem smooth_toFun (t : Fin B.length → ℂ) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (h.toFun t) := by
  have hsum : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
      (fun g => ∑ i, t i * (h.L i g : ℂ)) := by
    refine contMDiff_finsetSum fun i _ => ?_
    have hi : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (fun g => (h.L i g : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp_contMDiff (h.smooth i)
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (contMDiff_const.prodMk_space hi)
  show ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (fun g => Complex.exp (∑ i, t i * (h.L i g : ℂ)))
  exact ((Complex.contDiff_exp (n := ∞)).restrict_scalars (𝕜' := ℂ) ℝ).comp_contMDiff hsum

theorem toFun_iwasawa (t : Fin B.length → ℂ) (u : B.unipotentSubgroup F) (m : B.Levi F)
    (k : unitaryCompact F N) :
    h.toFun t (u.val * B.leviEmbedding F m * k.val) = leviPower B t m := by
  unfold toFun leviPower
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [h.iwasawa, Shahidi.complexPower_apply, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr
      (NNReal.coe_ne_zero.mpr (normalizedDeterminantAbs F (B.size i) (m i)).ne_zero)),
    ← Complex.ofReal_log (NNReal.coe_nonneg _), mul_comm]

theorem apply_mul_left_unipotent (t : Fin B.length → ℂ) {u : Langlands.GeneralLinear N F}
    (hu : u ∈ B.unipotentSubgroup F) (g : Langlands.GeneralLinear N F) :
    h.toFun t (u * g) = h.toFun t g := by
  obtain ⟨u', m, k, rfl⟩ := exists_unipotent_mul_levi_mul_compact (B := B) g
  rw [← mul_assoc, ← mul_assoc, h.toFun_iwasawa]
  exact h.toFun_iwasawa t ⟨u * u'.val, (B.unipotentSubgroup F).mul_mem hu u'.2⟩ m k

theorem apply_mul_left_levi (t : Fin B.length → ℂ) (m : B.Levi F)
    (g : Langlands.GeneralLinear N F) :
    h.toFun t (B.leviEmbedding F m * g) = leviPower B t m * h.toFun t g := by
  obtain ⟨u, a, k, rfl⟩ := exists_unipotent_mul_levi_mul_compact (B := B) g
  let u' := B.leviEmbedding F m * u.val * (B.leviEmbedding F m)⁻¹
  have hu' : u' ∈ B.unipotentSubgroup F := B.levi_conj_mem_unipotentSubgroup F m u.2
  have hg : B.leviEmbedding F m * (u.val * B.leviEmbedding F a * k.val) =
      u' * B.leviEmbedding F (m * a) * k.val := by
    rw [map_mul]
    dsimp [u']
    group
  rw [hg]
  calc h.toFun t (u' * B.leviEmbedding F (m * a) * k.val) = leviPower B t (m * a) :=
        h.toFun_iwasawa t ⟨u', hu'⟩ (m * a) k
    _ = _ := by rw [leviPower_mul, h.toFun_iwasawa]

theorem apply_mul_compact (t : Fin B.length → ℂ) (g : Langlands.GeneralLinear N F)
    {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) :
    h.toFun t (g * k) = h.toFun t g := by
  obtain ⟨u, a, k', rfl⟩ := exists_unipotent_mul_levi_mul_compact (B := B) g
  rw [h.toFun_iwasawa, mul_assoc]
  exact h.toFun_iwasawa t u a ⟨k'.val * k, (unitaryCompact F N).mul_mem k'.2 hk⟩

theorem apply_compact (t : Fin B.length → ℂ) {k : Langlands.GeneralLinear N F}
    (hk : k ∈ unitaryCompact F N) : h.toFun t k = 1 := by
  have h1 := h.toFun_iwasawa t 1 1 ⟨k, hk⟩
  simp only [OneMemClass.coe_one, map_one, one_mul, leviPower_one] at h1
  exact h1

/-- The flat section `g ↦ h_t(g) f(g)`. -/
def flat (t : Fin B.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ) :
    Langlands.GeneralLinear N F → ℂ :=
  fun g => h.toFun t g * f g

variable {π : Blocks F B} {s : Fin B.length → ℂ}
  (χ : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F →* ℂˣ)

theorem flat_mem_inducedKFinite
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (χ i g : ℂ) * v.val 1)
    (hχmem : ∀ i, (fun x => (χ i x : ℂ)) ∈ (π i).space) (t : Fin B.length → ℂ)
    (f : inducedKFinite π s) : h.flat t f ∈ inducedKFinite π (s + t) := by
  apply mem_inducedKFinite_of_character_covariance χ hχmem
  · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp ((h.smooth_toFun t).prodMk_space f.2.1.1)
  · refine ⟨fun u hu g => ?_, fun m g => ?_⟩
    · simp only [flat]
      rw [h.apply_mul_left_unipotent t hu]
      exact congrArg _ ((f.2.1.2 []).1 u hu g)
    · simp only [flat]
      rw [h.apply_mul_left_levi, inducedKFinite_character_covariance χ hχ f m g,
        characterInducingMultiplier_add]
      ring
  · rw [mem_kFiniteVectors_iff]
    have hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F)
          (f : Langlands.GeneralLinear N F → ℂ))) := f.2.2
    have hle : Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F)
          (h.flat t f)) ≤
        (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
          Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
            (k : Langlands.GeneralLinear N F) (f : Langlands.GeneralLinear N F → ℂ))).map
          (LinearMap.mulLeft ℂ (h.toFun t)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      refine ⟨_, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
      funext x
      change h.toFun t x * f.val (x * k.val) = h.toFun t (x * k.val) * f.val (x * k.val)
      rw [h.apply_mul_compact t x k.2]
    exact Submodule.finiteDimensional_of_le hle

theorem compactRestriction_flat
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (χ i g : ℂ) * v.val 1)
    (hχmem : ∀ i, (fun x => (χ i x : ℂ)) ∈ (π i).space) (t : Fin B.length → ℂ)
    (f : inducedKFinite π s) :
    compactRestriction (s := s + t)
        (⟨h.flat t f, h.flat_mem_inducedKFinite χ hχ hχmem t f⟩ : inducedKFinite π (s + t)) =
      compactRestriction f := by
  funext k m
  change (inducingCharacter B (s + t) m)⁻¹ *
      (h.toFun t (B.leviEmbedding F m * k.val) * f.val (B.leviEmbedding F m * k.val)) =
    (inducingCharacter B s m)⁻¹ * f.val (B.leviEmbedding F m * k.val)
  rw [h.apply_mul_left_levi, h.apply_compact t k.2, inducingCharacter_add, mul_inv, mul_one]
  have h1 := leviPower_ne_zero t m
  field_simp

end FlatWeight

end Langlands.NormalizedIntertwining.Archimedean
