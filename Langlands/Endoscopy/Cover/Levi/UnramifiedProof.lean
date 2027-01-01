import Langlands.Endoscopy.Cover.Levi.Unramified
import Langlands.Endoscopy.Cover.GenuineComparison
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Field.ProperSpace

/-! # Valuation parity and the canonical splitting of the unramified cover -/

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj Classical _root_.Topology

universe u v

namespace CoverDatum

variable {F K : Type u} [NontriviallyNormedField F] [NormedField K] [NormedAlgebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  {D : CoverDatum F K T R} {χ χ' : R → Kˣ → ℂˣ} {a : R} {x y π : Kˣ}

private theorem field_of_pair (hx : x ∈ D.pairUnits a) : x ∈ D.fieldUnits a :=
  fun σ hσ => hx σ (.inl hσ)

private theorem ratio_norm_one (h : ‖(x : K)‖ = ‖(y : K)‖) : ‖((x / y : Kˣ) : K)‖ = 1 := by
  rw [Units.val_div_eq_div_val, norm_div, h, div_self (norm_ne_zero_iff.mpr y.ne_zero)]

private theorem chi_eq_of_ratio (h : D.IsChi χ) (hx : x ∈ D.fieldUnits a)
    (hy : y ∈ D.fieldUnits a) (he : χ a (x / y) = 1) : χ a x = χ a y := by
  have hm := h.map_mul a _ ((D.fieldUnits a).div_mem hx hy) _ hy
  rwa [div_mul_cancel, he, one_mul] at hm

private theorem symmetric_act (σ : K ≃ₐ[F] K) : D.Symmetric (D.act σ a) ↔ D.Symmetric a := by
  constructor
  · rintro ⟨τ, ht⟩
    refine ⟨σ⁻¹ * (τ * σ), ?_⟩
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ht, ← D.commute, map_inv]
    exact Equiv.symm_apply_apply _ _
  · rintro ⟨τ, ht⟩
    refine ⟨σ * τ * σ⁻¹, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
      Equiv.Perm.mul_apply, ht, D.commute]

private theorem symmetric_neg : D.Symmetric (D.neg a) ↔ D.Symmetric a := by
  unfold AdmissibleSet.Symmetric
  simp only [D.commute, D.invol.injective.eq_iff]

private theorem pair_act (σ : K ≃ₐ[F] K) (hx : x ∈ D.pairUnits a) :
    Units.map (σ : K →* K) x ∈ D.pairUnits (D.act σ a) := by
  intro τ ht
  have he : D.act (σ⁻¹ * (τ * σ)) a = a ∨ D.act (σ⁻¹ * (τ * σ)) a = D.neg a := by
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, map_inv]
    rcases ht with h | h
    · exact Or.inl (by rw [h]; exact Equiv.symm_apply_apply _ _)
    · exact Or.inr (by rw [h, ← D.commute]; exact Equiv.symm_apply_apply _ _)
  exact (σ.apply_symm_apply (τ (σ (x : K)))).symm.trans (congrArg σ (hx _ he))

private theorem pair_neg (hx : x ∈ D.pairUnits a) : x ∈ D.pairUnits (D.neg a) := by
  intro τ ht
  apply hx τ
  simpa only [D.commute, D.invol.injective.eq_iff] using ht

/-- A shared uniformizer gives representatives in the pair field for the absolute values
of all nonzero index-field elements. -/
theorem SharedUniformizer.exists_pair (hπ : D.SharedUniformizer a π) (hx : x ∈ D.fieldUnits a) :
    ∃ y ∈ D.pairUnits a, ‖(y : K)‖ = ‖(x : K)‖ := by
  obtain ⟨n, hn⟩ := hπ.2.2 x hx
  exact ⟨π ^ n, (D.pairUnits a).zpow_mem hπ.1 n, by rw [Units.val_zpow_eq_zpow_val, norm_zpow, hn]⟩

variable [IsUltrametricDist F] [LocallyCompactSpace F] [FiniteDimensional F K]

private theorem norm_conjugate (σ : K ≃ₐ[F] K) (z : K) : ‖σ z‖ = ‖z‖ := by
  have : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  rw [NormedAlgebra.norm_eq_spectralNorm F, ← spectralNorm_eq_of_equiv,
    ← NormedAlgebra.norm_eq_spectralNorm]

/-- Galois norms have even valuation for a shared uniformizer. -/
theorem SharedUniformizer.not_isNorm (hπ : D.SharedUniformizer a π)
    (he : ‖(x : K)‖ = ‖(π : K)‖) : ¬ D.IsNorm a x := by
  rintro ⟨y, hy, σ, _, hxy⟩
  obtain ⟨n, hn⟩ := hπ.2.2 y hy
  have hp : 0 < ‖(π : K)‖ := norm_pos_iff.mpr π.ne_zero
  have heq : n + n = 1 := by
    apply (zpow_right_strictAnti₀ hp hπ.2.1).injective
    dsimp only
    rw [zpow_add₀ hp.ne', zpow_one, ← hn, ← he, hxy, norm_mul, norm_conjugate σ]
  omega

/-- Even for algebraic χ-data the pair-field restriction is unramified. -/
theorem IsChi.pair_eq_of_norm_eq (h : D.IsChi χ) (ha : D.Symmetric a)
    (hπ : D.SharedUniformizer a π) (hx : x ∈ D.pairUnits a) (hy : y ∈ D.pairUnits a)
    (he : ‖(x : K)‖ = ‖(y : K)‖) : χ a x = χ a y := by
  apply chi_eq_of_ratio h (field_of_pair hx) (field_of_pair hy)
  have hu := (D.pairUnits a).div_mem hx hy
  have hv : ‖((x / y * π : Kˣ) : K)‖ = ‖(π : K)‖ := by
    rw [Units.val_mul, norm_mul, ratio_norm_one he, one_mul]
  have hm := h.map_mul a _ (field_of_pair hu) _ (field_of_pair hπ.1)
  rw [h.quadratic a ha _ ((D.pairUnits a).mul_mem hu hπ.1), ite_eq_right (hπ.not_isNorm hv),
    h.quadratic a ha _ hπ.1, ite_eq_right (hπ.not_isNorm rfl)] at hm
  exact mul_right_cancel (hm.symm.trans (one_mul _).symm)

/-- Valuation formula for any shared uniformizer, on the index field. -/
theorem IsUnramifiedChi.parity (h : D.IsUnramifiedChi χ) (ha : D.Symmetric a)
    (hπ : D.SharedUniformizer a π) (hx : x ∈ D.fieldUnits a) (n : ℤ)
    (he : ‖(x : K)‖ = ‖(π : K)‖ ^ n) : χ a x = (-1 : ℂˣ) ^ n := by
  let f : D.fieldUnits a →* ℂˣ := MonoidHom.mk' (fun z => χ a z) fun z w =>
    h.1.map_mul a _ z.property _ w.property
  have hp := field_of_pair hπ.1
  have hpn := (D.fieldUnits a).zpow_mem hp n
  have he' : ‖(x : K)‖ = ‖((π ^ n : Kˣ) : K)‖ := by rw [Units.val_zpow_eq_zpow_val, norm_zpow, he]
  calc
    χ a x = χ a (π ^ n) := chi_eq_of_ratio h.1 hx hpn
      (h.2.2 a _ ((D.fieldUnits a).div_mem hx hpn) (.inr (ratio_norm_one he')))
    _ = (χ a π) ^ n := map_zpow f ⟨π, hp⟩ n
    _ = _ := by rw [h.1.quadratic a ha π hπ.1, ite_eq_right (hπ.not_isNorm rfl)]

private theorem continuous_norm_function [IsUltrametricDist K] (f : ℝ → ℂˣ) :
    Continuous (fun z : Kˣ => f ‖(z : K)‖) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply (continuousAt_const (y := f ‖(z : K)‖)).congr_of_eventuallyEq
  have hv : ∀ᶠ w : Kˣ in 𝓝 z, dist (w : K) (z : K) < ‖(z : K)‖ :=
    (Units.continuous_val.tendsto z).eventually (Metric.ball_mem_nhds _ (norm_pos_iff.mpr z.ne_zero))
  filter_upwards [hv] with w hw
  rw [dist_eq_norm, sub_eq_add_neg] at hw
  have he : ‖(w : K)‖ = ‖(z : K)‖ := by
    simpa only [norm_neg] using IsUltrametricDist.norm_eq_of_add_norm_lt_max
      (hw.trans_le (by simp : ‖(z : K)‖ ≤ max ‖(w : K)‖ ‖-(z : K)‖))
  simp only [he]

/-- Extend the prescribed sign on each symmetric pair field through the absolute value,
using the trivial character at asymmetric indices. -/
theorem IsChi.exists_unramified (h : D.IsChi χ)
    (hu : ∀ a, D.Symmetric a → ∃ π, D.SharedUniformizer a π) : ∃ χ', D.IsUnramifiedChi χ' := by
  let f (a : R) (r : ℝ) : ℂˣ := if D.Symmetric a then
      if e : ∃ z ∈ D.pairUnits a, ‖(z : K)‖ = r then χ a e.choose else 1
    else 1
  let ψ (a : R) (x : Kˣ) := f a ‖(x : K)‖
  have hs (a : R) (ha : D.Symmetric a) {x y : Kˣ} (hy : y ∈ D.pairUnits a)
      (he : ‖(y : K)‖ = ‖(x : K)‖) : ψ a x = χ a y := by
    obtain ⟨π, hπ⟩ := hu a ha
    have e : ∃ z ∈ D.pairUnits a, ‖(z : K)‖ = ‖(x : K)‖ := ⟨y, hy, he⟩
    dsimp only [ψ, f]
    rw [ite_eq_left ha, dite_eq_left e]
    exact h.pair_eq_of_norm_eq ha hπ e.choose_spec.1 hy (e.choose_spec.2.trans he.symm)
  have ht (a : R) (ha : ¬D.Symmetric a) (x : Kˣ) : ψ a x = 1 := by simp [ψ, f, ha]
  refine ⟨ψ, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro a x hx y hy
    by_cases ha : D.Symmetric a
    · obtain ⟨π, hπ⟩ := hu a ha
      obtain ⟨z, hz, ez⟩ := hπ.exists_pair hx
      obtain ⟨w, hw, ew⟩ := hπ.exists_pair hy
      rw [hs a ha hz ez, hs a ha hw ew,
        hs a ha ((D.pairUnits a).mul_mem hz hw) (by rw [Units.val_mul, Units.val_mul,
          norm_mul, norm_mul, ez, ew])]
      exact h.map_mul a _ (field_of_pair hz) _ (field_of_pair hw)
    · simp only [ht a ha, mul_one]
  · intro σ a x hx
    by_cases ha : D.Symmetric a
    · obtain ⟨π, hπ⟩ := hu a ha
      obtain ⟨z, hz, ez⟩ := hπ.exists_pair hx
      have he : ‖σ (z : K)‖ = ‖σ (x : K)‖ := by rw [norm_conjugate, norm_conjugate, ez]
      rw [hs a ha hz ez, hs _ ((symmetric_act σ).mpr ha) (pair_act σ hz)
        (x := Units.map (σ : K →* K) x) he]
      exact h.galois σ a z (field_of_pair hz)
    · rw [ht _ (mt (symmetric_act σ).mp ha), ht a ha]
  · intro a x hx
    by_cases ha : D.Symmetric a
    · obtain ⟨π, hπ⟩ := hu a ha
      obtain ⟨z, hz, ez⟩ := hπ.exists_pair hx
      rw [hs _ (symmetric_neg.mpr ha) (pair_neg hz) ez, hs a ha hz ez]
      exact h.neg a z (field_of_pair hz)
    · rw [ht _ (mt symmetric_neg.mp ha), ht a ha, inv_one]
  · intro a ha x hx
    exact (hs a ha hx rfl).trans (h.quadratic a ha x hx)
  · let : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra F
    exact fun a => (continuous_norm_function (K := K) (f a)).continuousOn
  · intro a x _ hx
    by_cases ha : D.Symmetric a
    · have he : ‖((1 : Kˣ) : K)‖ = ‖(x : K)‖ := by
        rw [Units.val_one, norm_one, hx.resolve_left (not_not.mpr ha)]
      rw [hs a ha (D.pairUnits a).one_mem he]
      have hm := h.map_mul a _ (D.fieldUnits a).one_mem _ (D.fieldUnits a).one_mem
      rw [one_mul] at hm
      exact mul_right_cancel (hm.symm.trans (one_mul _).symm)
    · exact ht a ha x

/-- Uniqueness holds on the field where each character is specified. -/
theorem IsUnramifiedChi.eq_on_field (h : D.IsUnramifiedChi χ) (h' : D.IsUnramifiedChi χ')
    (hu : ∀ a, D.Symmetric a → ∃ π, D.SharedUniformizer a π) (hx : x ∈ D.fieldUnits a) :
    χ a x = χ' a x := by
  by_cases ha : D.Symmetric a
  · obtain ⟨π, hπ⟩ := hu a ha
    obtain ⟨n, hn⟩ := hπ.2.2 x hx
    exact (h.parity ha hπ hx n hn).trans (h'.parity ha hπ hx n hn).symm
  · exact (h.2.2 a x hx (.inl ha)).trans (h'.2.2 a x hx (.inl ha)).symm

/-- Every index-field factor of the unramified character takes values in the signs. -/
theorem IsUnramifiedChi.sq_eq_one (h : D.IsUnramifiedChi χ)
    (hu : ∀ a, D.Symmetric a → ∃ π, D.SharedUniformizer a π) (hx : x ∈ D.fieldUnits a) :
    χ a x ^ 2 = 1 := by
  by_cases ha : D.Symmetric a
  · obtain ⟨π, hπ⟩ := hu a ha
    obtain ⟨n, hn⟩ := hπ.2.2 x hx
    rw [h.parity ha hπ hx n hn, pow_two, ← mul_zpow, neg_mul_neg, one_mul, one_zpow]
  · rw [h.2.2 a x hx (.inl ha), one_pow]

/-- The sign of a representative and the full orbit product both square to one. -/
theorem IsUnramifiedChi.genuine_sq_eq_one (h : D.IsUnramifiedChi χ)
    (hu : ∀ a, D.Symmetric a → ∃ π, D.SharedUniformizer a π)
    {θ : GenuineCharacter D.inl} (hθ : D.HasChiCharacter χ θ) (y : D.DoubleCover) :
    θ.val y ^ 2 = 1 := by
  obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective D.relations y
  change θ.val (D.toCover p) ^ 2 = 1
  rw [hθ, mul_pow, (mem_rootsOfUnity _ _).mp p.1.property, one_mul, orbitProduct,
    ← Finset.prod_pow]
  exact Finset.prod_eq_one fun O _ => h.sq_eq_one hu (p.2.property O).1

end CoverDatum

/-- A genuine sign character splits a topologically exact double cover into its two
coordinates. Its kernel is the image of the unique section on which it is trivial. -/
theorem GenuineCharacter.splitting_of_sq_eq_one {S X : Type*} [Group S] [Group X]
    [TopologicalSpace S] [TopologicalSpace X] {i : rootsOfUnity 2 ℂ →* X} {p : X →* S}
    (hX : TopologicalGroup.IsSES i p) (θ : GenuineCharacter i) (hsq : ∀ y, θ.val y ^ 2 = 1) :
    (∃! s : S →ₜ* X, ∀ x, p (s x) = x ∧ θ.val (s x) = 1) ∧
    ∃! e : X ≃ₜ* (S × rootsOfUnity 2 ℂ),
      (∀ y, (e y).1 = p y ∧ ((e y).2 : ℂˣ) = θ.val y) ∧
      ∀ z, e (i z) = (1, z) := by
  choose g hg ht using fun q : S × rootsOfUnity 2 ℂ =>
    GenuineCharacter.exists_in_fibre hX θ q.1 q.2 (fun y _ =>
      (hsq y).trans ((mem_rootsOfUnity _ _).mp q.2.property).symm)
  have hc : Continuous g := by
    apply GenuineCharacter.continuous_of_coordinates hX θ
    · rw [show p ∘ g = Prod.fst from funext hg]
      exact continuous_fst
    · rw [show θ.val ∘ g = fun q => (q.2 : ℂˣ) from funext ht]
      exact continuous_subtype_val.comp continuous_snd
  let e : X ≃ₜ* (S × rootsOfUnity 2 ℂ) := {
    toFun := fun y => (p y, ⟨θ.val y, (mem_rootsOfUnity _ _).mpr (hsq y)⟩)
    invFun := g
    left_inv := fun y => GenuineCharacter.joint_injective hX θ (hg _) (ht _)
    right_inv := fun q => Prod.ext (hg q) (Subtype.ext (ht q))
    map_mul' := fun y z => Prod.ext (map_mul p y z) (Subtype.ext (map_mul θ.val y z))
    continuous_toFun := hX.isOpenQuotientMap.continuous.prodMk (θ.val.continuous.subtype_mk _)
    continuous_invFun := hc }
  let s : S →ₜ* X := (e.symm : S × rootsOfUnity 2 ℂ →ₜ* X).comp (ContinuousMonoidHom.inl S _)
  have hs (x : S) : p (s x) = x ∧ θ.val (s x) = 1 := ⟨hg (x, 1), ht (x, 1)⟩
  refine ⟨⟨s, hs, ?_⟩, e, ⟨fun _ => ⟨rfl, rfl⟩, ?_⟩, ?_⟩
  · intro t h
    exact ContinuousMonoidHom.ext fun x => GenuineCharacter.joint_injective hX θ
      ((h x).1.trans (hs x).1.symm) ((h x).2.trans (hs x).2.symm)
  · intro z
    exact Prod.ext ((hX.mulExact (i z)).mpr ⟨z, rfl⟩) (Subtype.ext (θ.property z))
  · intro e' h
    exact ContinuousMulEquiv.ext fun y => Prod.ext (h.1 y).1 (Subtype.ext (h.1 y).2)

/-- The canonical unramified χ-data and the associated splitting of the point cover. -/
theorem unramifiedChi : UnramifiedChiStatement.{u,v} := by
  intro F K _ _ _ _ _ _ _ T R _ D hD hform hchi hu
  obtain ⟨χ₀, h₀⟩ := hchi
  obtain ⟨χ, h⟩ := h₀.exists_unramified hu
  refine ⟨⟨χ, h⟩, fun _ _ h₁ h₂ _ _ hx => h₁.eq_on_field h₂ hu hx,
    fun _ h₁ _ ha _ hπ _ hx n he => h₁.parity ha hπ hx n he, ?_⟩
  obtain ⟨θ, hθ, huniq⟩ := hform.1 χ h.1 h.2.1
  have hs := h.genuine_sq_eq_one hu hθ
  obtain ⟨_, _, _, _, _, hSES, _⟩ := hD
  refine ⟨θ, ⟨?_, hs, GenuineCharacter.splitting_of_sq_eq_one hSES θ hs⟩,
    fun θ' h' => huniq θ' (h'.1 χ h)⟩
  intro χ' h' p
  rw [hθ]
  apply congrArg (fun z => (p.1 : ℂˣ) * z)
  exact Finset.prod_congr rfl fun O _ => h.eq_on_field h' hu (p.2.property O).1

end Langlands.Endoscopy.Cover
