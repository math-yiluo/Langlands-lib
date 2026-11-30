import Langlands.BushnellKutzko.PositiveDepthTypeHeckeInvertibilityReductionStatement
import Langlands.BushnellKutzko.PositiveDepthTypeHeckeInjectivityReduction
import Langlands.Representation.Hecke.CosetKernelUnits
import Langlands.Representation.Compact.CompactGroupSmoothRepresentationProof
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Invertibility of the single-double-coset Hecke kernels of a simple type of kind (a),
from the dimension and factorization properties of its intertwining -/

open ValuativeRel
open scoped Pointwise InnerProductSpace

noncomputable section

namespace Langlands.BushnellKutzko

open Langlands.Hecke.CosetKernel

namespace HeckeInvertibility

universe uG uW uK uV

section Kernels

variable {G : Type uG} [Group G] {J : Subgroup G} {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ J W} {f p q : G → W →ₗ[ℂ] W} {x y s : G} {T S : W →ₗ[ℂ] W}

variable (ρ) in
/-- The intertwiners of `ρ` at `x` form a space of dimension at most one: each is a multiple of
any nonzero one. -/
def OneDim (x : G) : Prop :=
  ∀ T T' : W →ₗ[ℂ] W, IsIntertwinerAt ρ x T → IsIntertwinerAt ρ x T' → T ≠ 0 →
    ∃ c : ℂ, T' = c • T

variable (ρ) in
/-- Some nonzero map intertwines `ρ^x` with `ρ`. -/
def IntertwinesAt (x : G) : Prop :=
  ∃ T : W →ₗ[ℂ] W, IsIntertwinerAt ρ x T ∧ T ≠ 0

/-- The value of a Hecke kernel at `x⁻¹` intertwines `ρ^x` with `ρ`. -/
theorem isIntertwinerAt_apply_inv (hf : IsHeckeKernel ρ f) (x : G) :
    IsIntertwinerAt ρ x (f x⁻¹) := by
  simpa using hf.isIntertwinerAt x⁻¹

/-- On `J`, a Hecke kernel is determined by its value at `1`. -/
theorem apply_of_mem (hf : IsHeckeKernel ρ f) {g : G} (hg : g ∈ J) :
    f g = f 1 ∘ₗ ρ ⟨g, hg⟩ := by
  have := hf.mul_right 1 ⟨g, hg⟩
  rwa [one_mul] at this

theorem exists_of_cosetKernel_ne_zero {g : G} (h : cosetKernel ρ x T g ≠ 0) :
    ∃ a b : J, g = a * x⁻¹ * b := by
  by_contra hg
  exact h (cosetKernel_of_not_mem hg)

theorem cosetKernel_zero : cosetKernel ρ x (0 : W →ₗ[ℂ] W) = 0 := by
  rw [show (0 : W →ₗ[ℂ] W) = (0 : ℂ) • (0 : W →ₗ[ℂ] W) by simp, cosetKernel_smul, zero_smul]

theorem mem_of_mul_mem {a b : J} {g : G} (h : (a : G) * g * b ∈ J) : g ∈ J := by
  have := J.mul_mem (J.mul_mem (J.inv_mem a.2) h) (J.inv_mem b.2)
  rwa [show (a : G)⁻¹ * (a * g * b) * (b : G)⁻¹ = g by group] at this

theorem mem_doubleCoset_iff {x g : G} :
    g ∈ (J : Set G) * {x} * J ↔ ∃ a b : J, g = a * x * b := by
  constructor
  · rintro ⟨_, ⟨a, ha, _, rfl, rfl⟩, b, hb, rfl⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, ⟨a, a.2, x, rfl, rfl⟩, b, b.2, rfl⟩

theorem mem_doubleCoset_mul_iff {x s g : G} :
    g ∈ (J : Set G) * {x} * J * {s} * J ↔ ∃ a b c : J, g = a * x * b * s * c := by
  constructor
  · rintro ⟨_, ⟨v, hv, _, rfl, rfl⟩, c, hc, rfl⟩
    obtain ⟨a, b, rfl⟩ := mem_doubleCoset_iff.mp hv
    exact ⟨a, b, ⟨c, hc⟩, rfl⟩
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨_, ⟨_, mem_doubleCoset_iff.mpr ⟨a, b, rfl⟩, s, rfl, rfl⟩, c, c.2, rfl⟩

/-- The convolution of two coset kernels is supported on the product of their double cosets. -/
theorem conv_cosetKernel_support {g : G}
    (h : conv J (cosetKernel ρ x T) (cosetKernel ρ y S) g ≠ 0) :
    ∃ a b c : J, g = a * x⁻¹ * b * y⁻¹ * c := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_mul_of_conv_ne_zero h
  obtain ⟨a, b, rfl⟩ := exists_of_cosetKernel_ne_zero hu
  obtain ⟨b', c, rfl⟩ := exists_of_cosetKernel_ne_zero hv
  exact ⟨a, b * b', c, by push_cast; group⟩

theorem conv_zero_left : conv J (0 : G → W →ₗ[ℂ] W) p = 0 := by
  funext g
  simp [conv, cosetSum]

theorem id_ne_zero [Nontrivial W] : (LinearMap.id : W →ₗ[ℂ] W) ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  intro h
  exact hw (by simpa using congrArg (fun L : W →ₗ[ℂ] W => L w) h)

theorem unit_ne_zero [Nontrivial W] : unit ρ ≠ (0 : G → W →ₗ[ℂ] W) := by
  intro h
  have := congrFun h 1
  rw [unit_one] at this
  exact id_ne_zero this

theorem isConvUnit_ne_zero [Nontrivial W] (hf : IsConvUnit J ρ f) : f ≠ 0 := by
  rintro rfl
  obtain ⟨p, -, -, h, -⟩ := hf
  rw [conv_zero_left] at h
  exact unit_ne_zero h.symm

/-- A right inverse together with a left inverse gives a two-sided inverse. -/
theorem isConvUnit_of_left_right (hf : IsHeckeKernel ρ f) (hff : IsCosetFinite J f)
    (hp : IsHeckeKernel ρ p) (hpf : IsCosetFinite J p) (hq : IsHeckeKernel ρ q)
    (hqf : IsCosetFinite J q) (hfp : conv J f p = unit ρ) (hqf' : conv J q f = unit ρ) :
    IsConvUnit J ρ f := by
  have hpq : p = q := by
    calc p = conv J (unit ρ) p := (unit_conv hp).symm
      _ = conv J (conv J q f) p := by rw [hqf']
      _ = conv J q (conv J f p) := conv_assoc hf hp hqf.1 hff.1
      _ = q := by rw [hfp, conv_unit hq]
  exact ⟨p, hp, hpf, hfp, hpq ▸ hqf'⟩

/-- If `f * p` and `p * f` are nonzero multiples of the unit, `f` is invertible. -/
theorem isConvUnit_of_smul_unit (hf : IsHeckeKernel ρ f) (hff : IsCosetFinite J f)
    (hp : IsHeckeKernel ρ p) (hpf : IsCosetFinite J p) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h₁ : conv J f p = α • unit ρ) (h₂ : conv J p f = β • unit ρ) : IsConvUnit J ρ f :=
  isConvUnit_of_left_right hf hff (hp.smul α⁻¹) (isCosetFinite_smul α⁻¹ hpf) (hp.smul β⁻¹)
    (isCosetFinite_smul β⁻¹ hpf)
    (by rw [conv_smul_right _ hff.1, h₁, smul_smul, inv_mul_cancel₀ hα, one_smul])
    (by rw [conv_smul_left _ hpf.1, h₂, smul_smul, inv_mul_cancel₀ hβ, one_smul])

/-- The identity intertwines `ρ` with itself at `1`. -/
theorem isIntertwinerAt_one_id : IsIntertwinerAt ρ 1 (LinearMap.id : W →ₗ[ℂ] W) := by
  intro h h' hh' w
  have : h' = h := Subtype.ext (by simpa using hh')
  simp [this]

/-- With one-dimensional self-intertwining at `1`, a Hecke kernel vanishing off `J` is a
multiple of the unit kernel. -/
theorem eq_smul_unit [Nontrivial W] (h1 : OneDim ρ 1) (hf : IsHeckeKernel ρ f)
    (hsupp : ∀ g, f g ≠ 0 → g ∈ J) : ∃ c : ℂ, f = c • unit ρ ∧ f 1 = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := h1 _ _ isIntertwinerAt_one_id
    (by simpa only [inv_one] using isIntertwinerAt_apply_inv hf 1) id_ne_zero
  refine ⟨c, ?_, hc⟩
  funext g
  by_cases hg : g ∈ J
  · rw [apply_of_mem hf hg, hc, Pi.smul_apply, unit_of_mem hg]
    ext w
    simp
  · rw [Pi.smul_apply, unit_of_not_mem hg, smul_zero]
    by_contra h
    exact hg (hsupp g h)

end Kernels

section Unitary

variable {G : Type uG} [Group G] {J : Subgroup G} {W : Type uW} [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {ρ : Representation ℂ J W}
  {f : G → W →ₗ[ℂ] W}

/-- The adjoint kernel `f^*(g) = f(g⁻¹)^*`. -/
def adjointKernel (f : G → W →ₗ[ℂ] W) (g : G) : W →ₗ[ℂ] W :=
  LinearMap.adjoint (f g⁻¹)

theorem adjoint_rho (hρ : ∀ (j : J) (v w : W), ⟪ρ j v, ρ j w⟫_ℂ = ⟪v, w⟫_ℂ) (j : J) :
    LinearMap.adjoint (ρ j) = ρ j⁻¹ := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro v w
  have : ρ j⁻¹ (ρ j w) = w := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [← hρ j⁻¹ v (ρ j w), this]

theorem isHeckeKernel_adjointKernel (hρ : ∀ (j : J) (v w : W), ⟪ρ j v, ρ j w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hf : IsHeckeKernel ρ f) : IsHeckeKernel ρ (adjointKernel f) where
  left_mul a g := by
    unfold adjointKernel
    rw [show ((a : G) * g)⁻¹ = g⁻¹ * ((a⁻¹ : J) : G) by simp, hf.mul_right,
      LinearMap.adjoint_comp, adjoint_rho hρ, inv_inv]
  mul_right g b := by
    unfold adjointKernel
    rw [show (g * (b : G))⁻¹ = ((b⁻¹ : J) : G) * g⁻¹ by simp, hf.left_mul,
      LinearMap.adjoint_comp, adjoint_rho hρ, inv_inv]

theorem adjointKernel_adjointKernel (f : G → W →ₗ[ℂ] W) :
    adjointKernel (adjointKernel f) = f := by
  funext g
  simp [adjointKernel, LinearMap.adjoint_adjoint]

theorem isCosetFinite_adjointKernel (hf : IsCosetFinite J f) :
    IsCosetFinite J (adjointKernel f) :=
  ⟨hf.2.subset (cosetSupport_subset fun g h0 => by simp [adjointKernel, h0]),
    hf.1.subset (cosetSupport_subset fun g h0 => by simp [adjointKernel, h0])⟩

theorem adjointKernel_ne_zero (hf0 : f ≠ 0) : adjointKernel f ≠ 0 := by
  intro h
  apply hf0
  rw [← adjointKernel_adjointKernel f, h]
  funext g
  simp [adjointKernel]

/-- **Positivity.** For a nonzero Hecke kernel `f`, `(f * f^*)(1) = ∑_{yJ} f(y) f(y)^*` is
nonzero. -/
theorem conv_adjointKernel_one_ne_zero (hf : IsHeckeKernel ρ f) (hff : IsCosetFinite J f)
    (hf0 : f ≠ 0) : conv J f (adjointKernel f) 1 ≠ 0 := by
  obtain ⟨g, hg⟩ : ∃ g, f g ≠ 0 := by
    by_contra hne
    exact hf0 (funext fun g => by
      by_contra h
      exact hne ⟨g, h⟩)
  obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J g
  have hc : f (QuotientGroup.mk g : G ⧸ J).out ≠ 0 := by
    rw [hj, hf.mul_right]
    exact comp_rho_ne_zero hg j
  have hc' : LinearMap.adjoint (f (QuotientGroup.mk g : G ⧸ J).out) ≠ 0 := by
    intro h
    apply hc
    rw [← LinearMap.adjoint_adjoint (f _), h, map_zero]
  obtain ⟨v, hv⟩ : ∃ v, LinearMap.adjoint (f (QuotientGroup.mk g : G ⧸ J).out) v ≠ 0 := by
    by_contra hne
    exact hc' (LinearMap.ext fun w => by
      by_contra h
      exact hne ⟨w, h⟩)
  intro h0
  let L : (W →ₗ[ℂ] W) →+ ℝ :=
    { toFun := fun A => RCLike.re ⟪v, A v⟫_ℂ
      map_zero' := by simp
      map_add' := fun A B => by simp }
  have hL : ∀ A, L A = RCLike.re ⟪v, A v⟫_ℂ := fun _ => rfl
  have hsum : L (conv J f (adjointKernel f) 1) =
      cosetSum J (fun y => L (f y ∘ₗ adjointKernel f (y⁻¹ * 1))) :=
    map_cosetSum L (IsHeckeKernel.conv_summand_finite hff.1 1)
  have hterm : ∀ y, L (f y ∘ₗ adjointKernel f (y⁻¹ * 1)) =
      ‖LinearMap.adjoint (f y) v‖ ^ 2 := by
    intro y
    rw [hL, mul_one, LinearMap.comp_apply, adjointKernel, inv_inv,
      ← LinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
  have hpos : 0 < cosetSum J (fun y => L (f y ∘ₗ adjointKernel f (y⁻¹ * 1))) := by
    simp only [hterm]
    unfold cosetSum
    refine finsum_pos (fun d => by positivity)
      ⟨QuotientGroup.mk g, pow_pos (norm_pos_iff.mpr hv) 2⟩ ?_
    show (Function.support fun d : G ⧸ J => ‖LinearMap.adjoint (f d.out) v‖ ^ 2).Finite
    refine (hasFiniteSupport_out hff.1).subset ?_
    intro d hd
    simp only [Function.mem_support, ne_eq] at hd ⊢
    intro h
    exact hd (by simp [h])
  rw [h0, map_zero] at hsum
  exact (ne_of_lt hpos) hsum

theorem conv_adjointKernel_left_one_ne_zero
    (hρ : ∀ (j : J) (v w : W), ⟪ρ j v, ρ j w⟫_ℂ = ⟪v, w⟫_ℂ) (hf : IsHeckeKernel ρ f)
    (hff : IsCosetFinite J f) (hf0 : f ≠ 0) : conv J (adjointKernel f) f 1 ≠ 0 := by
  have := conv_adjointKernel_one_ne_zero (isHeckeKernel_adjointKernel hρ hf)
    (isCosetFinite_adjointKernel hff) (adjointKernel_ne_zero hf0)
  rwa [adjointKernel_adjointKernel] at this

variable [Nontrivial W]
  (hρ : ∀ (j : J) (v w : W), ⟪ρ j v, ρ j w⟫_ℂ = ⟪v, w⟫_ℂ)
  (hfin : ∀ y : G, (Set.range fun a : J => (QuotientGroup.mk ((a : G) * y) : G ⧸ J)).Finite)
  (h1 : OneDim ρ 1)
include hρ hfin h1

/-- **Kernels at elements normalizing `J`.** If `x` normalizes `J`, every coset kernel at `x`
with nonzero value is invertible. -/
theorem isConvUnit_of_normalizes {x : G} (hxJ : ∀ g, x * g * x⁻¹ ∈ J ↔ g ∈ J)
    {T : W →ₗ[ℂ] W} (hT : IsIntertwinerAt ρ x T) (hT0 : T ≠ 0) :
    IsConvUnit J ρ (cosetKernel ρ x T) := by
  have hf := isHeckeKernel_cosetKernel hT
  have hff : IsCosetFinite J (cosetKernel ρ x T) := isCosetFinite_cosetKernel (hfin x⁻¹) (hfin x)
  have hf0 := cosetKernel_ne_zero hT hT0
  have hs := isHeckeKernel_adjointKernel hρ hf
  have hsf := isCosetFinite_adjointKernel hff
  have hinv : ∀ z, adjointKernel (cosetKernel ρ x T) z ≠ 0 →
      ∃ a b : J, z = a * x * b := by
    intro z hz
    have hz' : cosetKernel ρ x T z⁻¹ ≠ 0 := fun h0 => hz (by simp [adjointKernel, h0])
    obtain ⟨c, d, hcd⟩ := exists_of_cosetKernel_ne_zero hz'
    exact ⟨d⁻¹, c⁻¹, by rw [← inv_inv z, hcd]; push_cast; group⟩
  have h₁ : ∀ g, conv J (cosetKernel ρ x T) (adjointKernel (cosetKernel ρ x T)) g ≠ 0 →
      g ∈ J := by
    intro g hg
    obtain ⟨y, z, hy, hz, rfl⟩ := exists_mul_of_conv_ne_zero hg
    obtain ⟨a, b, rfl⟩ := exists_of_cosetKernel_ne_zero hy
    obtain ⟨c, d, rfl⟩ := hinv z hz
    have hm : x⁻¹ * ((b * c : J) : G) * x ∈ J := by
      refine (hxJ _).mp ?_
      rw [show x * (x⁻¹ * ((b * c : J) : G) * x) * x⁻¹ = ((b * c : J) : G) by group]
      exact (b * c).2
    rw [show (a : G) * x⁻¹ * b * (c * x * d) = a * (x⁻¹ * ((b * c : J) : G) * x) * d by
      push_cast; group]
    exact J.mul_mem (J.mul_mem a.2 hm) d.2
  have h₂ : ∀ g, conv J (adjointKernel (cosetKernel ρ x T)) (cosetKernel ρ x T) g ≠ 0 →
      g ∈ J := by
    intro g hg
    obtain ⟨y, z, hy, hz, rfl⟩ := exists_mul_of_conv_ne_zero hg
    obtain ⟨a, b, rfl⟩ := hinv y hy
    obtain ⟨c, d, rfl⟩ := exists_of_cosetKernel_ne_zero hz
    have hm : x * ((b * c : J) : G) * x⁻¹ ∈ J := (hxJ _).mpr (b * c).2
    rw [show (a : G) * x * b * (c * x⁻¹ * d) = a * (x * ((b * c : J) : G) * x⁻¹) * d by
      push_cast; group]
    exact J.mul_mem (J.mul_mem a.2 hm) d.2
  obtain ⟨α, hα, hα1⟩ := eq_smul_unit h1 (hf.conv hs hff.1) h₁
  obtain ⟨β, hβ, hβ1⟩ := eq_smul_unit h1 (hs.conv hf hsf.1) h₂
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact conv_adjointKernel_one_ne_zero hf hff hf0 (by rw [hα1, zero_smul])
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact conv_adjointKernel_left_one_ne_zero hρ hf hff hf0 (by rw [hβ1, zero_smul])
  exact isConvUnit_of_smul_unit hf hff hs hsf hα0 hβ0 hα hβ

/-- **Kernels at involutions.** Let `s` be an involution with `I_s(ρ)` of dimension at most one,
such that every element of `J s J s J` intertwining `ρ` lies in `J` or `J s J`. Then every coset
kernel at `s` with nonzero value is invertible: it satisfies a quadratic relation
`f * f = α • e + β • f`, and `α ≠ 0` by positivity. -/
theorem isConvUnit_of_involution {s : G} (hs : OneDim ρ s) (hss : s * s = 1)
    (hsupp : ∀ g : G, (∃ a b c : J, g = a * s * b * s * c) → IntertwinesAt ρ g →
      g ∈ J ∨ ∃ a b : J, g = a * s * b)
    {T : W →ₗ[ℂ] W} (hT : IsIntertwinerAt ρ s T) (hT0 : T ≠ 0) :
    IsConvUnit J ρ (cosetKernel ρ s T) := by
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hss
  by_cases hsJ : s ∈ J
  · refine isConvUnit_of_normalizes hρ hfin h1 (fun g => ⟨fun h => ?_, fun h => ?_⟩) hT hT0
    · exact mem_of_mul_mem (a := ⟨s, hsJ⟩) (b := ⟨s⁻¹, J.inv_mem hsJ⟩) h
    · exact J.mul_mem (J.mul_mem hsJ h) (J.inv_mem hsJ)
  have hf := isHeckeKernel_cosetKernel hT
  have hff : IsCosetFinite J (cosetKernel ρ s T) := isCosetFinite_cosetKernel (hfin s⁻¹) (hfin s)
  have hnot : ∀ g ∈ J, ¬ ∃ a b : J, g = a * s⁻¹ * b := by
    rintro g hg ⟨a, b, rfl⟩
    apply hsJ
    rw [← hsinv]
    exact mem_of_mul_mem hg
  have hf1 : cosetKernel ρ s T 1 = 0 := cosetKernel_of_not_mem (hnot 1 J.one_mem)
  have hh := hf.conv hf hff.1
  obtain ⟨α, hα⟩ := h1 _ _ isIntertwinerAt_one_id
    (by simpa only [inv_one] using isIntertwinerAt_apply_inv hh 1) id_ne_zero
  obtain ⟨β, hβ⟩ := hs _ _ hT (isIntertwinerAt_apply_inv hh s) hT0
  have hq : conv J (cosetKernel ρ s T) (cosetKernel ρ s T) =
      α • unit ρ + β • cosetKernel ρ s T := by
    funext g
    simp only [Pi.add_apply, Pi.smul_apply]
    by_cases hgJ : g ∈ J
    · rw [unit_of_mem hgJ, cosetKernel_of_not_mem (hnot g hgJ), smul_zero, add_zero,
        apply_of_mem hh hgJ, hα]
      ext w
      simp
    · by_cases hgs : ∃ a b : J, g = a * s⁻¹ * b
      · obtain ⟨a, b, rfl⟩ := hgs
        rw [unit_of_not_mem hgJ, smul_zero, zero_add, cosetKernel_apply hT, hh.mul_right,
          hh.left_mul, hβ]
        ext w
        simp
      · rw [unit_of_not_mem hgJ, cosetKernel_of_not_mem hgs, smul_zero, smul_zero, add_zero]
        by_contra hne
        obtain ⟨a, b, c, hg⟩ := conv_cosetKernel_support hne
        have hint : IntertwinesAt ρ g⁻¹ := ⟨_, hh.isIntertwinerAt g, hne⟩
        rcases hsupp g⁻¹ ⟨c⁻¹, b⁻¹, a⁻¹, by rw [hg]; push_cast; group⟩ hint with
          hJ' | ⟨a', b', hab⟩
        · exact hgJ (inv_mem_iff.mp hJ')
        · exact hgs ⟨b'⁻¹, a'⁻¹, by rw [← inv_inv g, hab]; push_cast; group⟩
  have hfs : ∀ g, adjointKernel (cosetKernel ρ s T) g ≠ 0 → ∃ a b : J, g = a * s⁻¹ * b := by
    intro g hg
    have : cosetKernel ρ s T g⁻¹ ≠ 0 := fun h0 => hg (by simp [adjointKernel, h0])
    obtain ⟨a, b, hab⟩ := exists_of_cosetKernel_ne_zero this
    have key : g = ((b⁻¹ : J) : G) * s * ((a⁻¹ : J) : G) := by
      rw [← inv_inv g, hab]; push_cast; group
    exact ⟨b⁻¹, a⁻¹, by rw [key, hsinv]⟩
  have hstar := eq_cosetKernel (isHeckeKernel_adjointKernel hρ hf) hfs
  obtain ⟨γ, hγ⟩ := hs _ _ hT
    (isIntertwinerAt_apply_inv (isHeckeKernel_adjointKernel hρ hf) s) hT0
  rw [hγ, cosetKernel_smul] at hstar
  have hpos := conv_adjointKernel_one_ne_zero hf hff (cosetKernel_ne_zero hT hT0)
  rw [hstar, conv_smul_right _ hff.1, hq] at hpos
  have hα0 : α ≠ 0 := by
    rintro rfl
    apply hpos
    simp [hf1]
  exact isConvUnit_of_quadratic hf hff (Units.mk0 α hα0) β (by rw [Units.val_mk0]; exact hq)

/-- **Invertibility along a factorization.** Let `p` normalize `J` and intertwine `ρ`, and let
`s₁, …, s_k` be involutions as in `isConvUnit_of_involution`, such that the intertwining
elements of `J (p s₁ ⋯ s_j) J s_{j+1} J` lie in `J (p s₁ ⋯ s_{j+1}) J`. If the intertwining at
`p s₁ ⋯ s_k` has dimension at most one, every coset kernel at an element of
`J (p s₁ ⋯ s_k) J` with nonzero value is invertible. -/
theorem isConvUnit_of_factorization {p : G} {l : List G}
    (hpJ : ∀ g, p * g * p⁻¹ ∈ J ↔ g ∈ J) (hp : IntertwinesAt ρ p)
    (hl : ∀ s ∈ l, OneDim ρ s ∧ s * s = 1 ∧ IntertwinesAt ρ s ∧
      ∀ g : G, (∃ a b c : J, g = a * s * b * s * c) → IntertwinesAt ρ g →
        g ∈ J ∨ ∃ a b : J, g = a * s * b)
    (hchain : ∀ (j : ℕ) (hj : j < l.length) (g : G),
      (∃ a b c : J, g = a * (p * (l.take j).prod) * b * l[j] * c) → IntertwinesAt ρ g →
        ∃ a b : J, g = a * (p * (l.take (j + 1)).prod) * b)
    (hlast : OneDim ρ (p * l.prod)) {x : G} (hx : ∃ a b : J, x = a * (p * l.prod) * b)
    {Θ : W →ₗ[ℂ] W} (hΘ : IsIntertwinerAt ρ x Θ) (hΘ0 : Θ ≠ 0) :
    IsConvUnit J ρ (cosetKernel ρ x Θ) := by
  have key : ∀ j, j ≤ l.length → ∃ T, IsIntertwinerAt ρ (p * (l.take j).prod) T ∧ T ≠ 0 ∧
      IsConvUnit J ρ (cosetKernel ρ (p * (l.take j).prod) T) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨T, hT, hT0⟩ := hp
      rw [show p * (l.take 0).prod = p by simp]
      exact ⟨T, hT, hT0, isConvUnit_of_normalizes hρ hfin h1 hpJ hT hT0⟩
    | succ j ih =>
      intro hj
      have hjl : j < l.length := hj
      obtain ⟨T, hT, hT0, hu⟩ := ih hjl.le
      obtain ⟨hs1, hss, ⟨Ts, hTs, hTs0⟩, hsupp⟩ := hl (l[j]) (List.getElem_mem hjl)
      have hus := isConvUnit_of_involution hρ hfin h1 hs1 hss hsupp hTs hTs0
      have hFu := IsConvUnit.conv (isHeckeKernel_cosetKernel hTs)
        (isCosetFinite_cosetKernel (hfin _) (hfin _)) (isHeckeKernel_cosetKernel hT)
        (isCosetFinite_cosetKernel (hfin _) (hfin _)) hus hu
      have hFH := (isHeckeKernel_cosetKernel hTs).conv (isHeckeKernel_cosetKernel hT)
        (isCosetFinite_cosetKernel (ρ := ρ) (T := Ts) (hfin (l[j])⁻¹) (hfin (l[j]))).1
      have hFs : ∀ g, conv J (cosetKernel ρ (l[j]) Ts) (cosetKernel ρ (p * (l.take j).prod) T) g
          ≠ 0 → ∃ a b : J, g = a * (p * (l.take (j + 1)).prod)⁻¹ * b := by
        intro g hg
        obtain ⟨a, b, c, hg'⟩ := conv_cosetKernel_support hg
        obtain ⟨a', b', h'⟩ := hchain j hjl g⁻¹
          ⟨c⁻¹, b⁻¹, a⁻¹, by rw [hg']; push_cast; group⟩ ⟨_, hFH.isIntertwinerAt g, hg⟩
        exact ⟨b'⁻¹, a'⁻¹, by rw [← inv_inv g, h']; push_cast; group⟩
      have heq := eq_cosetKernel hFH hFs
      refine ⟨_, isIntertwinerAt_apply_inv hFH _, fun h0 => ?_, ?_⟩
      · rw [h0, cosetKernel_zero] at heq
        exact isConvUnit_ne_zero hFu heq
      · rw [← heq]
        exact hFu
  obtain ⟨T, hT, hT0, hu⟩ := key l.length le_rfl
  rw [List.take_length] at hT hu
  obtain ⟨a, b, rfl⟩ := hx
  have hf := isHeckeKernel_cosetKernel hΘ
  have hfs : ∀ g, cosetKernel ρ (a * (p * l.prod) * b) Θ g ≠ 0 →
      ∃ a' b' : J, g = a' * (p * l.prod)⁻¹ * b' := by
    intro g hg
    obtain ⟨a', b', hab⟩ := exists_of_cosetKernel_ne_zero hg
    exact ⟨a' * b⁻¹, a⁻¹ * b', by rw [hab]; push_cast; group⟩
  have heq := eq_cosetKernel hf hfs
  obtain ⟨c, hc⟩ := hlast _ _ hT (isIntertwinerAt_apply_inv hf _) hT0
  rw [hc, cosetKernel_smul] at heq
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at heq
    exact cosetKernel_ne_zero hΘ hΘ0 heq
  rw [heq]
  have := IsConvUnit.smul (isCosetFinite_cosetKernel (hfin _) (hfin _)) (Units.mk0 c hc0) hu
  rwa [Units.val_mk0] at this

end Unitary

section Form

variable {K : Type uK} [Group K] {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- An arbitrary complex vector space has a positive definite Hermitian core (the standard form
in the coordinates of a basis). -/
@[instance_reducible]
def basisCore : InnerProductSpace.Core ℂ V := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  let f : V →ₗ[ℂ] lp (fun _ : Module.Free.ChooseBasisIndex ℂ V => ℂ) 2 :=
    { toFun := fun x => ⟨(fun i => b.repr x i),
        (memℓp_zero (b.repr x).hasFiniteSupport).of_exponent_ge (by positivity)⟩
      map_add' := fun x y => by
        apply lp.ext; funext i; exact DFunLike.congr_fun (map_add b.repr x y) i
      map_smul' := fun a x => by
        apply lp.ext; funext i; exact DFunLike.congr_fun (map_smul b.repr a x) i }
  have hf : Function.Injective f := by
    intro x y h
    apply b.repr.injective
    exact Finsupp.ext fun i => congrArg (fun z => z i) h
  let c : InnerProductSpace.Core ℂ (lp (fun _ : Module.Free.ChooseBasisIndex ℂ V => ℂ) 2) :=
    InnerProductSpace.toCore
  exact
    { inner := fun x y => c.inner (f x) (f y)
      conj_inner_symm := fun x y => c.conj_inner_symm (f x) (f y)
      re_inner_nonneg := fun x => c.re_inner_nonneg (f x)
      add_left := fun x y z => by rw [map_add, c.add_left]
      smul_left := fun x y a => by rw [map_smul, c.smul_left]
      definite := fun x hx => hf (by rw [map_zero]; exact c.definite (f x) hx) }

/-- Averaging a positive definite core over the finite image of a representation gives an
invariant positive definite form. -/
def averagedForm (σ : Representation ℂ K V) (hσ : (Set.range σ).Finite)
    (c : InnerProductSpace.Core ℂ V) : InvariantPositiveForm σ where
  inner x y := ∑ A ∈ hσ.toFinset, c.inner (A x) (A y)
  conj_inner_symm x y := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun A _ => c.conj_inner_symm (A x) (A y)
  re_inner_nonneg x := by
    rw [map_sum]
    exact Finset.sum_nonneg fun A _ => c.re_inner_nonneg (A x)
  add_left x y z := by
    simp_rw [map_add, c.add_left]
    exact Finset.sum_add_distrib
  smul_left x y a := by
    simp_rw [map_smul, c.smul_left]
    rw [Finset.mul_sum]
  definite x hx := by
    have hx' : ∑ A ∈ hσ.toFinset, c.inner (A x) (A x) = 0 := hx
    have h1 : (1 : Module.End ℂ V) ∈ hσ.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨1, map_one σ⟩
    have hre : ∑ A ∈ hσ.toFinset, RCLike.re (c.inner (A x) (A x)) = 0 := by
      rw [← map_sum, hx', map_zero]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun A _ => c.re_inner_nonneg (A x))).mp hre 1 h1
    let _ : InnerProductSpace.Core ℂ V := c
    exact (InnerProductSpace.Core.normSq_eq_zero (𝕜 := ℂ)).mp h0
  invariant g x y := by
    show ∑ A ∈ hσ.toFinset, c.inner (A (σ g x)) (A (σ g y)) =
      ∑ A ∈ hσ.toFinset, c.inner (A x) (A y)
    refine Finset.sum_nbij' (fun A => A * σ g) (fun A => A * σ g⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      rw [Set.Finite.mem_toFinset] at hA ⊢
      obtain ⟨h, rfl⟩ := hA
      exact ⟨h * g, map_mul σ h g⟩
    · intro A hA
      rw [Set.Finite.mem_toFinset] at hA ⊢
      obtain ⟨h, rfl⟩ := hA
      exact ⟨h * g⁻¹, map_mul σ h g⁻¹⟩
    · intro A _
      rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    · intro A _
      rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    · intro A _
      rfl

/-- A representation of a compact group trivial on an open normal subgroup has finite image. -/
theorem finite_range_of_openNormal [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (σ : Representation ℂ K V) (N : OpenSubgroup K) (hNn : (N : Subgroup K).Normal)
    (hN : ∀ n ∈ N, ∀ v : V, σ n v = v) : (Set.range σ).Finite := by
  have : Finite (K ⧸ (N : Subgroup K)) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have hle : (N : Subgroup K) ≤ σ.ker := fun n hn => by
    rw [MonoidHom.mem_ker]
    exact LinearMap.ext (hN n hn)
  refine (Set.finite_range (QuotientGroup.lift (N : Subgroup K) σ hle)).subset ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨(k : K ⧸ (N : Subgroup K)), rfl⟩

end Form

section Intertwining

variable {G : Type uG} [Group G] {J : Subgroup G} {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ J W} {x : G} {T : W →ₗ[ℂ] W}

/-- A map intertwining `ρ^x` with `ρ` (`IsIntertwinerAt`) as an element of `I_x(ρ)`. -/
def toIntertwiningSpace (hT : IsIntertwinerAt ρ x T) : intertwiningSpace ρ ρ x :=
  ⟨T, fun h => LinearMap.ext fun w => by
    show T (ρ (intertwiningDomainConj J J x h) w) = ρ (intertwiningDomainIncl J J x h) (T w)
    exact hT _ _ (coe_intertwiningDomainConj J J x h) w⟩

theorem intertwines_of_intertwinesAt (h : IntertwinesAt ρ x) : Intertwines ρ ρ x := by
  obtain ⟨T, hT, hT0⟩ := h
  exact ⟨toIntertwiningSpace hT, fun h0 =>
    hT0 (congrArg Representation.IntertwiningMap.toLinearMap h0)⟩

theorem intertwinesAt_of_intertwines (h : Intertwines ρ ρ x) : IntertwinesAt ρ x := by
  obtain ⟨Θ, hΘ⟩ := h
  exact ⟨Θ.toLinearMap, isIntertwinerAt_of_intertwiningSpace Θ,
    fun h0 => hΘ (Representation.IntertwiningMap.ext h0)⟩

/-- `dim I_x(ρ) ≤ 1` gives `OneDim ρ x`. -/
theorem oneDim_of_finrank_le_one [FiniteDimensional ℂ W]
    (h : Module.finrank ℂ (intertwiningSpace ρ ρ x) ≤ 1) : OneDim ρ x := by
  intro T T' hT hT' hT0
  let L : intertwiningSpace ρ ρ x →ₗ[ℂ] (W →ₗ[ℂ] W) :=
    { toFun := fun Θ => Θ.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L := fun a b hab => Representation.IntertwiningMap.ext hab
  have : Module.Finite ℂ (intertwiningSpace ρ ρ x) := Module.Finite.of_injective L hL
  obtain ⟨v, hv⟩ := (finrank_le_one_iff).mp h
  obtain ⟨c₁, hc₁⟩ := hv (toIntertwiningSpace hT)
  obtain ⟨c₂, hc₂⟩ := hv (toIntertwiningSpace hT')
  have e₁ : c₁ • L v = T := by rw [← map_smul, hc₁]; rfl
  have e₂ : c₂ • L v = T' := by rw [← map_smul, hc₂]; rfl
  have hc₁0 : c₁ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at e₁
    exact hT0 e₁.symm
  refine ⟨c₂ / c₁, ?_⟩
  rw [← e₁, ← e₂, smul_smul, div_mul_cancel₀ _ hc₁0]

/-- The factorization theorem with the positivity supplied by an invariant positive form. -/
theorem isConvUnit_of_factorization_of_form [FiniteDimensional ℂ W] [Nontrivial W]
    (b : InvariantPositiveForm ρ)
    (hfin : ∀ y : G, (Set.range fun a : J => (QuotientGroup.mk ((a : G) * y) : G ⧸ J)).Finite)
    (h1 : OneDim ρ 1) {p : G} {l : List G}
    (hpJ : ∀ g, p * g * p⁻¹ ∈ J ↔ g ∈ J) (hp : IntertwinesAt ρ p)
    (hl : ∀ s ∈ l, OneDim ρ s ∧ s * s = 1 ∧ IntertwinesAt ρ s ∧
      ∀ g : G, (∃ a b c : J, g = a * s * b * s * c) → IntertwinesAt ρ g →
        g ∈ J ∨ ∃ a b : J, g = a * s * b)
    (hchain : ∀ (j : ℕ) (hj : j < l.length) (g : G),
      (∃ a b c : J, g = a * (p * (l.take j).prod) * b * l[j] * c) → IntertwinesAt ρ g →
        ∃ a b : J, g = a * (p * (l.take (j + 1)).prod) * b)
    (hlast : OneDim ρ (p * l.prod)) {x : G} (hx : ∃ a b : J, x = a * (p * l.prod) * b)
    {Θ : W →ₗ[ℂ] W} (hΘ : IsIntertwinerAt ρ x Θ) (hΘ0 : Θ ≠ 0) :
    IsConvUnit J ρ (cosetKernel ρ x Θ) := by
  let _ : NormedAddCommGroup W :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ W _ _ _ b.toInnerProductCore
  let _ : InnerProductSpace ℂ W := InnerProductSpace.ofCore b.toInnerProductCore.toCore
  exact isConvUnit_of_factorization (fun j v w => b.invariant j v w) hfin h1 hpJ hp hl hchain
    hlast hx hΘ hΘ0

end Intertwining

end HeckeInvertibility

open HeckeInvertibility

universe uF uρ

/-- **The reduction**: the dimension property (`PositiveDepthTypeIntertwiningDimensionStatement`)
and the factorization property (`PositiveDepthTypeHeckeFactorizationStatement`) of the
intertwining of a simple type of kind (a) imply invertibility of its single-double-coset Hecke
kernels (`PositiveDepthTypeHeckeInvertibilityStatement`). -/
theorem positiveDepthTypeHeckeInvertibilityReduction :
    PositiveDepthTypeHeckeInvertibilityReductionStatement.{uF, uρ} := by
  intro hdim hfac F _ _ _ _ n hn ψF J ρ S q e hdata x hx Θ hΘ
  obtain ⟨hc, ho⟩ := (GLSimpleTypeData.positiveDepth S q e hdata).isCompact_isOpen
  have hfin := finite_orbit_mk_of_isCompact_isOpen hc ho
  have hfd : FiniteDimensional ℂ (ρ : Type uρ) := by
    obtain ⟨_, _, _, _, hrest⟩ := hdata
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨Ψ⟩⟩ := hrest
    exact LinearEquiv.finiteDimensional Ψ.toLinearEquiv.symm
  have : CompactSpace J := isCompact_iff_compactSpace.mp hc
  obtain ⟨N, hNn, hN⟩ :=
    Renard.CompactRepresentation.exists_openNormal_trivial_of_finiteDimensional
      ρ.representation ρ.isSmooth
  have hrange := finite_range_of_openNormal ρ.representation N hNn hN
  let b := averagedForm ρ.representation hrange basisCore
  have hW : Nontrivial (ρ : Type uρ) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hΘ (Representation.IntertwiningMap.ext (LinearMap.ext fun w => Subsingleton.elim _ _))
  have hdim' : ∀ y : GeneralLinear n F,
      Matrix.GeneralLinearGroup.toLin y ∈ centralizerUnitGroup S.b →
        OneDim ρ.representation y :=
    fun y hy => oneDim_of_finrank_le_one (hdim F n hn ψF J ρ S q e hdata y hy)
  obtain ⟨p, l, hpB, hpJ, hpI, hl, hxpl, hchain⟩ :=
    hfac F n hn ψF J ρ S q e hdata x hx ⟨Θ, hΘ⟩
  have hpJ' : ∀ g, p * g * p⁻¹ ∈ J ↔ g ∈ J := by
    intro g
    conv_lhs => rw [← hpJ]
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨h, hh, he⟩
      have : h = g := by simpa [MulAut.conj_apply] using he
      exact this ▸ hh
    · intro hg
      exact ⟨g, hg, rfl⟩
  have hl' : ∀ s ∈ l, OneDim ρ.representation s ∧ s * s = 1 ∧
      IntertwinesAt ρ.representation s ∧
      ∀ g : GeneralLinear n F, (∃ a b c : J, g = a * s * b * s * c) →
        IntertwinesAt ρ.representation g → g ∈ J ∨ ∃ a b : J, g = a * s * b := by
    intro s hs
    obtain ⟨hsB, hss, hsI, hsupp⟩ := hl s hs
    refine ⟨hdim' s hsB, hss, intertwinesAt_of_intertwines hsI, fun g hg hgI => ?_⟩
    rcases hsupp g (mem_doubleCoset_mul_iff.mpr hg) (intertwines_of_intertwinesAt hgI) with
      h | h
    · exact Or.inl h
    · exact Or.inr (mem_doubleCoset_iff.mp h)
  have hchain' : ∀ (j : ℕ) (hj : j < l.length) (g : GeneralLinear n F),
      (∃ a b c : J, g = a * (p * (l.take j).prod) * b * l[j] * c) →
        IntertwinesAt ρ.representation g →
          ∃ a b : J, g = a * (p * (l.take (j + 1)).prod) * b :=
    fun j hj g hg hgI => mem_doubleCoset_iff.mp
      (hchain j hj g (mem_doubleCoset_mul_iff.mpr hg) (intertwines_of_intertwinesAt hgI))
  have hplB : Matrix.GeneralLinearGroup.toLin (p * l.prod) ∈ centralizerUnitGroup S.b := by
    rw [map_mul, map_list_prod]
    refine Subgroup.mul_mem _ hpB (list_prod_mem fun y hy => ?_)
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
    exact (hl s hs).1
  exact isConvUnit_of_factorization_of_form b hfin
    (hdim' 1 (by rw [map_one]; exact Subgroup.one_mem _)) hpJ' (intertwinesAt_of_intertwines hpI)
    hl' hchain' (hdim' _ hplB) (mem_doubleCoset_iff.mp hxpl)
    (isIntertwinerAt_of_intertwiningSpace Θ)
    (fun h0 => hΘ (Representation.IntertwiningMap.ext h0))

end Langlands.BushnellKutzko
