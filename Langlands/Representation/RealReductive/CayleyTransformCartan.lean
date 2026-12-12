import Langlands.Representation.RealReductive.InvariantIntegralJumpRelationStatement
import Langlands.Representation.RealReductive.CompactCartanRootPlane
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.CartanMaximalAbelian
import Langlands.Representation.RealReductive.CartanRootAction
import Langlands.Representation.RealReductive.CartanSubgroupRegular
import Langlands.Representation.RealReductive.CartanRootCharacterExp
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate
import Langlands.Representation.RealReductive.CartanCoverExponential
import Langlands.Representation.RealReductive.ThetaStableCartanRootDecomposition
import Langlands.Representation.RealReductive.CasimirElement

/-!
# The Cayley transform of a θ-stable Cartan subalgebra at a noncompact imaginary root

Let `𝔥` be a θ-stable Cartan subalgebra and `α` a noncompact imaginary root of `𝔥`. The module
constructs a normalized root plane `(T, U, V)` of `α` (`Im α(T) = 1`, `[U, V] = T`, `T ∈ 𝔥 ∩ ⁰𝔤`),
and for every root plane `(U, V)` of `α` it studies `𝔥' = ker α ⊕ ℝ V`
(`cayleyCartan`): `𝔥'` is a θ-stable Cartan subalgebra whose split rank is one more than that
of `𝔥`; `V` and `Y − Im α(Y) T` lie in `𝔥' ∩ ⁰𝔤`; an element `s` of the Cartan subgroup of `𝔥`
with `ξ_α(s) = 1` lies in the Cartan subgroup of `𝔥'`; and if moreover `ξ_β(s) ≠ 1` for the
roots `β ≠ ±α` of a positive system, then `ξ_{β'}(s) ≠ 1` for every imaginary root `β'` of
`𝔥'`.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open private imaginaryRootPlane_rotation imaginaryRootPlane_bracket exists_im_ne_zero from
  Langlands.Representation.RealReductive.CompactCartanRootPlane
open private cartanRoot_conj_dagger from
  Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-! ### Brackets and the Lie algebra of `⁰G` -/

omit [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] in
/-- `tr((PQ − QP) Z) = 0` when `Z` commutes with `P`. -/
theorem regularTrace_commutator_mul_eq_zero {P Q Z : 𝔸} (hP : Commute P Z) :
    regularTrace 𝔸 ((P * Q - Q * P) * Z) = 0 := by
  rw [sub_mul, map_sub, mul_assoc Q P Z, hP.eq, ← mul_assoc, regularTrace_mul_swap (Q * Z) P,
    mul_assoc, sub_self]

/-- Brackets lie in the Lie algebra of `⁰G`: they are trace-orthogonal to `𝔞_G`. -/
theorem lie_mem_lieZeroGroup (X Y : R.lieAlgebra) : ⁅X, Y⁆ ∈ R.lieZeroGroup := by
  apply R.orthogonal_lieSplitComponent_le_lieZeroGroup
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro Z hZ
  obtain ⟨hd, hc⟩ := R.mem_lieSplitComponent_iff_commute.mp hZ
  have hcomm (W : R.lieAlgebra) : Commute (W : 𝔸) (Z : 𝔸) := (hc W).symm
  have hb : ((⁅X, Y⁆ : R.lieAlgebra) : 𝔸) = (X : 𝔸) * Y - (Y : 𝔸) * X := by
    rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
  have h1 : regularTrace 𝔸 (R.dagger (Z : 𝔸) * ((⁅X, Y⁆ : R.lieAlgebra) : 𝔸)) = 0 := by
    rw [hd, regularTrace_mul_swap, hb]
    exact regularTrace_commutator_mul_eq_zero (hcomm X)
  have h2 : regularTrace 𝔸 (R.dagger ((⁅X, Y⁆ : R.lieAlgebra) : 𝔸) * (Z : 𝔸)) = 0 := by
    rw [hb, map_sub, R.dagger.apply_mul, R.dagger.apply_mul]
    exact regularTrace_commutator_mul_eq_zero (hcomm (R.daggerLie Y))
  change R.lieTraceBilinForm Z ⁅X, Y⁆ = 0
  rw [R.lieTraceBilinForm_apply, involutionTraceForm_apply, h1, h2, add_zero]

theorem coe_mem_zeroGroupLieAlgebra {X : R.lieAlgebra} (hX : X ∈ R.lieZeroGroup) :
    (X : 𝔸) ∈ R.zeroGroupLieAlgebra := by
  rw [← R.range_zeroLieAlgebraInclusion] at hX
  obtain ⟨Y, hY⟩ := hX
  rw [← hY]
  exact Y.property

/-- The bracket of two symmetric vectors is skew. -/
theorem lie_mem_realKAlgebra_of_mem_pSpace {X Y : R.lieAlgebra} (hX : X ∈ R.pSpace)
    (hY : Y ∈ R.pSpace) : ⁅X, Y⁆ ∈ R.realKAlgebra := by
  rw [R.mem_realKAlgebra, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, map_sub,
    R.dagger.apply_mul, R.dagger.apply_mul, R.mem_pSpace.mp hX, R.mem_pSpace.mp hY, neg_sub]

/-! ### Imaginary roots -/

variable {α : 𝔥 →ₗ[ℝ] ℂ}

theorem root_eq_im_mul_I (hα : R.IsImaginaryCartanRoot 𝔥 α) (Y : 𝔥) :
    α Y = ((α Y).im : ℂ) * Complex.I :=
  Complex.ext (by simp [hα.2 Y]) (by simp)

theorem exists_root_im_eq_one (hα : R.IsImaginaryCartanRoot 𝔥 α) : ∃ T : 𝔥, (α T).im = 1 := by
  obtain ⟨Z, hZ⟩ := exists_im_ne_zero R hα
  refine ⟨((α Z).im)⁻¹ • Z, ?_⟩
  rw [map_smul, Complex.real_smul, Complex.im_ofReal_mul, inv_mul_cancel₀ hZ]

theorem root_sub_im_smul_eq_zero (hα : R.IsImaginaryCartanRoot 𝔥 α) {T : 𝔥}
    (hT : (α T).im = 1) (Y : 𝔥) : α (Y - (α Y).im • T) = 0 := by
  have hY := root_eq_im_mul_I hα Y
  have hT' : α T = Complex.I := by rw [root_eq_im_mul_I hα T, hT, Complex.ofReal_one, one_mul]
  rw [map_sub, map_smul, hT', Complex.real_smul]
  exact sub_eq_zero.mpr hY

theorem root_eq_zero_of_mem_pSpace (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hα : R.IsImaginaryCartanRoot 𝔥 α) (Z : 𝔥) (hZ : (Z : R.lieAlgebra) ∈ R.pSpace) :
    α Z = 0 :=
  Complex.ext (hα.2 Z) (cartanRoot_im_eq_zero_of_mem_pSpace h𝔥 hα.1 Z hZ)

/-! ### Existence of a normalized root plane -/

/-- The real and imaginary coefficients of a vector of `𝔭_ℂ` lie in `𝔭`. -/
theorem complexRe_mem_pSpace_of_mem_span {E : R.complexLieAlgebra}
    (hE : E ∈ Submodule.span ℂ
      (Set.range fun X : R.pSpace => (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))) :
    R.complexRe E ∈ R.pSpace ∧ R.complexIm E ∈ R.pSpace := by
  induction hE using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, rfl⟩ := hx
    rw [complexRe_tmul, complexIm_tmul, Complex.one_re, Complex.one_im, one_smul, zero_smul]
    exact ⟨X.2, R.pSpace.zero_mem⟩
  | zero =>
    rw [map_zero, map_zero]
    exact ⟨R.pSpace.zero_mem, R.pSpace.zero_mem⟩
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact ⟨R.pSpace.add_mem hx.1 hy.1, R.pSpace.add_mem hx.2 hy.2⟩
  | smul c x _ hx =>
    rw [complexRe_smul, complexIm_smul]
    exact ⟨R.pSpace.sub_mem (R.pSpace.smul_mem _ hx.1) (R.pSpace.smul_mem _ hx.2),
      R.pSpace.add_mem (R.pSpace.smul_mem _ hx.1) (R.pSpace.smul_mem _ hx.2)⟩

/-- **Normalized root planes of noncompact imaginary roots** of a θ-stable Cartan subalgebra:
`T ∈ 𝔥 ∩ ⁰𝔤`, `U, V ∈ 𝔭` with `Im α(T) = 1`, `[Z, U] = −Im α(Z) V`, `[Z, V] = Im α(Z) U` and
`[U, V] = T`. -/
theorem exists_normalizedNoncompactCartanRootPlane_of_isThetaStableCartan
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hα : R.IsNoncompactImaginaryCartanRoot 𝔥 α) :
    ∃ (T : R.cartanZeroLieAlgebra 𝔥) (U V : R.lieAlgebra),
      (α (R.cartanZeroToCartan 𝔥 T)).im = 1 ∧ R.IsNoncompactCartanRootPlane α U V ∧
        ⁅U, V⁆ = (R.cartanZeroToCartan 𝔥 T : R.lieAlgebra) := by
  have hh : R.IsCartanSubalgebra 𝔥 := h𝔥.1
  obtain ⟨E, hE, hE0⟩ := (Submodule.ne_bot_iff _).mp hα.1.1.2
  obtain ⟨hXp, hYp⟩ := complexRe_mem_pSpace_of_mem_span (hα.2 hE)
  set X := R.complexRe E
  set Y := R.complexIm E
  have hXY : E = (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y := R.eq_one_tmul_complexRe_add E
  have hRoot : (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y ∈ R.cartanRootSpace 𝔥 α := hXY ▸ hE
  have hLie := imaginaryRootPlane_rotation R hα.1 hRoot
  obtain ⟨Z, hZ⟩ := exists_im_ne_zero R hα.1
  have hX0 : X ≠ 0 := by
    intro hX0
    have hYZ := (hLie Z).1
    rw [hX0, lie_zero, eq_comm, smul_eq_zero] at hYZ
    have hY0 := hYZ.resolve_left (neg_ne_zero.mpr hZ)
    apply hE0
    rw [hXY, hX0, hY0, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  have hBracket := imaginaryRootPlane_bracket R hh α hLie
  set H := R.corootVector 𝔥 α
  set s := R.lieAlgebraTraceForm X X
  have hH : R.IsCorootVector 𝔥 α H :=
    R.isCorootVector_corootVector 𝔥 (R.existsUnique_isCorootVector hh α).exists
  have hs : 0 < s := by
    change 0 < R.lieAlgebraTraceForm X X
    have hpos := R.dagger_isPositive (X : 𝔸) (fun he => hX0 (Subtype.ext he))
    rw [R.mem_pSpace.mp hXp] at hpos
    simpa only [R.lieAlgebraTraceForm_apply, regularTrace_apply] using hpos
  have hHk : (H : R.lieAlgebra) ∈ R.realKAlgebra := by
    have hk : ⁅X, Y⁆ ∈ R.realKAlgebra := lie_mem_realKAlgebra_of_mem_pSpace hXp hYp
    rw [hBracket] at hk
    have h' := R.realKAlgebra.smul_mem s⁻¹ hk
    rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at h'
  have hH0 : (H : R.lieAlgebra) ≠ 0 := by
    intro h0
    apply hZ
    rw [← hH Z, h0]
    simp [traceForm]
  set a := (α H).im
  have ha : 0 < a := by
    have hpos := R.dagger_isPositive ((H : R.lieAlgebra) : 𝔸) (fun he => hH0 (Subtype.ext he))
    rw [R.mem_realKAlgebra.mp hHk, neg_mul, ← regularTrace_apply, map_neg,
      regularTrace_apply] at hpos
    have h2 : -LinearMap.trace ℝ 𝔸 (LinearMap.mulLeft ℝ
        (((H : R.lieAlgebra) : 𝔸) * ((H : R.lieAlgebra) : 𝔸))) = a := hH H
    linarith
  have hroot : R.IsRoot 𝔥 α := hα.1.1
  let T : R.cartanZeroLieAlgebra 𝔥 := a⁻¹ • R.corootVectorInCartanZeroLieAlgebra hh hroot
  have hT : R.cartanZeroToCartan 𝔥 T = a⁻¹ • H := by
    rw [map_smul, cartanZeroToCartan_corootVectorInCartanZeroLieAlgebra]
  let c := (Real.sqrt (s * a))⁻¹
  have hd : 0 < Real.sqrt (s * a) := Real.sqrt_pos_of_pos (mul_pos hs ha)
  have hc : c ≠ 0 := inv_ne_zero hd.ne'
  have hLieUV (W : 𝔥) : ⁅(W : R.lieAlgebra), c • X⁆ = -(α W).im • (c • Y) ∧
      ⁅(W : R.lieAlgebra), c • Y⁆ = (α W).im • (c • X) := by
    constructor
    · rw [lie_smul, (hLie W).1, smul_comm c]
    · rw [lie_smul, (hLie W).2, smul_comm c]
  refine ⟨T, c • X, c • Y, ?_, ⟨R.pSpace.smul_mem c hXp, R.pSpace.smul_mem c hYp,
    smul_ne_zero hc hX0, hLieUV, imaginaryRootPlane_bracket R hh α hLieUV⟩, ?_⟩
  · rw [hT, map_smul, Complex.real_smul, Complex.im_ofReal_mul, inv_mul_cancel₀ ha.ne']
  · have hscale : c * c * s = a⁻¹ := by
      dsimp only [c]
      field_simp [hd.ne', ha.ne']
      nlinarith [Real.sq_sqrt (mul_nonneg hs.le ha.le)]
    rw [hT]
    change ⁅c • X, c • Y⁆ = a⁻¹ • (H : R.lieAlgebra)
    rw [smul_lie, lie_smul, smul_smul, hBracket, smul_smul, hscale]

/-! ### Root planes and root spaces -/

theorem eq_of_complexRe_eq_of_complexIm_eq {X Y : R.complexLieAlgebra}
    (h1 : R.complexRe X = R.complexRe Y) (h2 : R.complexIm X = R.complexIm Y) : X = Y := by
  rw [R.eq_one_tmul_complexRe_add X, R.eq_one_tmul_complexRe_add Y, h1, h2]

/-- `1 ⊗ U + i ⊗ V` is a root vector of an imaginary root `α` rotating the plane `(U, V)`. -/
theorem rootPlane_mem_cartanRootSpace (hα : R.IsImaginaryCartanRoot 𝔥 α) {U V : R.lieAlgebra}
    (hUV : ∀ Z : 𝔥, ⁅(Z : R.lieAlgebra), U⁆ = -(α Z).im • V ∧
      ⁅(Z : R.lieAlgebra), V⁆ = (α Z).im • U) :
    (1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V ∈ R.cartanRootSpace 𝔥 α := by
  rw [mem_cartanRootSpace]
  intro Y
  have hre : R.complexRe ((1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V) = U := by simp
  have him : R.complexIm ((1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V) = V := by simp
  apply eq_of_complexRe_eq_of_complexIm_eq
  · rw [complexRe_lie, complexRe_smul, hre, him, (hUV Y).1, hα.2 Y, zero_smul, zero_sub, neg_smul]
  · rw [complexIm_lie, complexIm_smul, hre, him, (hUV Y).2, hα.2 Y, zero_smul, add_zero]

/-! ### The Cayley transform `𝔥' = ker α ⊕ ℝ V` -/

/-- `ker α ⊕ ℝ V`, as a subspace of `𝔤`. -/
def cayleySubmodule (α : 𝔥 →ₗ[ℝ] ℂ) (V : R.lieAlgebra) : Submodule ℝ R.lieAlgebra :=
  (LinearMap.ker α).map 𝔥.incl.toLinearMap ⊔ Submodule.span ℝ {V}

theorem mem_cayleySubmodule {V X : R.lieAlgebra} :
    X ∈ cayleySubmodule α V ↔ ∃ Z : 𝔥, α Z = 0 ∧ ∃ b : ℝ, X = (Z : R.lieAlgebra) + b • V := by
  rw [cayleySubmodule, Submodule.mem_sup]
  constructor
  · rintro ⟨y, ⟨Z, hZ, rfl⟩, z, hz, rfl⟩
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨Z, hZ, b, rfl⟩
  · rintro ⟨Z, hZ, b, rfl⟩
    exact ⟨Z, ⟨Z, hZ, rfl⟩, b • V, Submodule.mem_span_singleton.mpr ⟨b, rfl⟩, rfl⟩

variable {U V : R.lieAlgebra}

theorem lie_eq_zero_of_mem_cayleySubmodule (hh : R.IsCartanSubalgebra 𝔥)
    (hUV : R.IsNoncompactCartanRootPlane α U V) {X Y : R.lieAlgebra}
    (hX : X ∈ cayleySubmodule α V) (hY : Y ∈ cayleySubmodule α V) : ⁅X, Y⁆ = 0 := by
  obtain ⟨Z, hZ, b, rfl⟩ := mem_cayleySubmodule.mp hX
  obtain ⟨Z', hZ', b', rfl⟩ := mem_cayleySubmodule.mp hY
  have hZV : ⁅(Z : R.lieAlgebra), V⁆ = 0 := by
    rw [(hUV.2.2.2.1 Z).2, hZ, Complex.zero_im, zero_smul]
  have hVZ' : ⁅V, (Z' : R.lieAlgebra)⁆ = 0 := by
    rw [← lie_skew, (hUV.2.2.2.1 Z').2, hZ', Complex.zero_im, zero_smul, neg_zero]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hZV, hVZ',
    lie_eq_zero_of_isCartanSubalgebra hh Z.2 Z'.2, smul_zero, add_zero]

/-- **The Cayley transform** `𝔥' = ker α ⊕ ℝ V` of `𝔥` along a noncompact root plane `(U, V)` of
`α`, an abelian Lie subalgebra. -/
def cayleyCartan (hh : R.IsCartanSubalgebra 𝔥) (hUV : R.IsNoncompactCartanRootPlane α U V) :
    LieSubalgebra ℝ R.lieAlgebra :=
  { cayleySubmodule α V with
    lie_mem' := fun {X Y} hX hY => by
      change ⁅X, Y⁆ ∈ cayleySubmodule α V
      rw [lie_eq_zero_of_mem_cayleySubmodule hh hUV hX hY]
      exact (cayleySubmodule α V).zero_mem }

theorem mem_cayleyCartan (hh : R.IsCartanSubalgebra 𝔥) (hUV : R.IsNoncompactCartanRootPlane α U V)
    {X : R.lieAlgebra} :
    X ∈ cayleyCartan hh hUV ↔ ∃ Z : 𝔥, α Z = 0 ∧ ∃ b : ℝ, X = (Z : R.lieAlgebra) + b • V :=
  mem_cayleySubmodule

theorem mem_cayleyCartan_of_root_eq_zero (hh : R.IsCartanSubalgebra 𝔥)
    (hUV : R.IsNoncompactCartanRootPlane α U V) {Z : 𝔥} (hZ : α Z = 0) :
    (Z : R.lieAlgebra) ∈ cayleyCartan hh hUV :=
  (mem_cayleyCartan hh hUV).mpr ⟨Z, hZ, 0, by rw [zero_smul, add_zero]⟩

theorem mem_cayleyCartan_right (hh : R.IsCartanSubalgebra 𝔥)
    (hUV : R.IsNoncompactCartanRootPlane α U V) : V ∈ cayleyCartan hh hUV :=
  (mem_cayleyCartan hh hUV).mpr ⟨0, map_zero α, 1, by rw [one_smul, ZeroMemClass.coe_zero,
    zero_add]⟩

theorem not_mem_cartan_right (hh : R.IsCartanSubalgebra 𝔥) (hα : R.IsImaginaryCartanRoot 𝔥 α)
    (hUV : R.IsNoncompactCartanRootPlane α U V) : V ∉ 𝔥 := by
  intro hV
  obtain ⟨Z, hZ⟩ := exists_im_ne_zero R hα
  have h := (hUV.2.2.2.1 Z).2
  rw [lie_eq_zero_of_isCartanSubalgebra hh Z.2 hV, eq_comm, smul_eq_zero] at h
  exact hUV.2.2.1 (h.resolve_left hZ)

theorem finrank_sup_span_singleton_of_not_mem {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] {W : Submodule ℝ M} {v : M} (hv : v ∉ W) :
    Module.finrank ℝ ↥(W ⊔ Submodule.span ℝ {v}) = Module.finrank ℝ W + 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ W.zero_mem)
  have hd : W ⊓ Submodule.span ℝ {v} = ⊥ :=
    disjoint_iff.mp (Submodule.disjoint_span_singleton.mpr fun h => absurd h hv)
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {v})
  rw [hd, finrank_bot, add_zero, finrank_span_singleton hv0] at h
  exact h

theorem finrank_cayleyCartan (hh : R.IsCartanSubalgebra 𝔥) (hα : R.IsImaginaryCartanRoot 𝔥 α)
    (hUV : R.IsNoncompactCartanRootPlane α U V) :
    Module.finrank ℝ (cayleyCartan hh hUV) = Module.finrank ℝ 𝔥 := by
  obtain ⟨T₀, hT₀⟩ := exists_root_im_eq_one hα
  set K := (LinearMap.ker α).map 𝔥.incl.toLinearMap
  have hK : K ≤ 𝔥.toSubmodule := by
    rintro _ ⟨Z, _, rfl⟩
    exact Z.2
  have hVK : V ∉ K := fun h => not_mem_cartan_right hh hα hUV (hK h)
  have hTK : (T₀ : R.lieAlgebra) ∉ K := by
    rintro ⟨Z, hZ, hZT⟩
    have hZT' : Z = T₀ := Subtype.ext hZT
    rw [hZT', SetLike.mem_coe, LinearMap.mem_ker] at hZ
    have h' := congrArg Complex.im hZ
    rw [hT₀, Complex.zero_im] at h'
    exact one_ne_zero h'
  have h𝔥eq : 𝔥.toSubmodule = K ⊔ Submodule.span ℝ {(T₀ : R.lieAlgebra)} := by
    apply le_antisymm
    · intro Y hY
      rw [Submodule.mem_sup]
      refine ⟨Y - (α ⟨Y, hY⟩).im • (T₀ : R.lieAlgebra),
        ⟨⟨Y, hY⟩ - (α ⟨Y, hY⟩).im • T₀,
          LinearMap.mem_ker.mpr (root_sub_im_smul_eq_zero hα hT₀ _), rfl⟩,
        (α ⟨Y, hY⟩).im • (T₀ : R.lieAlgebra),
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), sub_add_cancel _ _⟩
    · exact sup_le hK ((Submodule.span_singleton_le_iff_mem _ _).mpr T₀.2)
  have h1 : Module.finrank ℝ 𝔥 = Module.finrank ℝ K + 1 := by
    rw [← finrank_sup_span_singleton_of_not_mem hTK, ← h𝔥eq]
    rfl
  have h2 : Module.finrank ℝ (cayleyCartan hh hUV) = Module.finrank ℝ K + 1 :=
    finrank_sup_span_singleton_of_not_mem hVK
  rw [h1, h2]

theorem daggerLie_mem_cayleyCartan (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hα : R.IsImaginaryCartanRoot 𝔥 α) (hUV : R.IsNoncompactCartanRootPlane α U V)
    {X : R.lieAlgebra} (hX : X ∈ cayleyCartan h𝔥.1 hUV) :
    R.daggerLie X ∈ cayleyCartan h𝔥.1 hUV := by
  obtain ⟨Z, hZ, b, rfl⟩ := (mem_cayleyCartan h𝔥.1 hUV).mp hX
  have hd := daggerLie_mem_of_isThetaStableCartan h𝔥 Z Z.2
  have hZd : α ⟨R.daggerLie Z, hd⟩ = 0 := by
    have h := cartanRoot_conj_dagger h𝔥 hα.1 Z
    rw [hZ] at h
    simpa using congrArg (starRingEnd ℂ) h
  have hV : R.daggerLie V = V := Subtype.ext (R.mem_pSpace.mp hUV.2.1)
  refine (mem_cayleyCartan h𝔥.1 hUV).mpr ⟨⟨R.daggerLie Z, hd⟩, hZd, b, ?_⟩
  rw [map_add, map_smul, hV]

/-- **The Cayley transform is a θ-stable Cartan subalgebra.** -/
theorem isThetaStableCartan_cayleyCartan (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hα : R.IsImaginaryCartanRoot 𝔥 α) (hUV : R.IsNoncompactCartanRootPlane α U V) :
    R.IsThetaStableCartan (cayleyCartan h𝔥.1 hUV) := by
  have hdag := fun X (hX : X ∈ cayleyCartan h𝔥.1 hUV) => daggerLie_mem_cayleyCartan h𝔥 hα hUV hX
  refine ⟨R.isCartanSubalgebra_of_finrank_eq_rank_of_dagger_stable
    (fun X hX Y hY => lie_eq_zero_of_mem_cayleySubmodule h𝔥.1 hUV hX hY) hdag ?_, ?_⟩
  · rw [← R.finrank_cartan_eq_rank h𝔥.1]
    exact finrank_cayleyCartan h𝔥.1 hα hUV
  · apply le_antisymm
    · rintro _ ⟨X, hX, rfl⟩
      change -(R.daggerLie X) ∈ cayleyCartan h𝔥.1 hUV
      exact neg_mem (hdag X hX)
    · intro X hX
      refine ⟨R.lieCartan X, neg_mem (hdag X hX), ?_⟩
      apply Subtype.ext
      simp only [coe_lieCartan, map_neg, R.dagger.apply_apply, neg_neg]

/-- **The split rank of the Cayley transform** is one more than that of `𝔥`. -/
theorem splitRank_cayleyCartan (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hα : R.IsImaginaryCartanRoot 𝔥 α) (hUV : R.IsNoncompactCartanRootPlane α U V) :
    R.splitRank (cayleyCartan h𝔥.1 hUV) = R.splitRank 𝔥 + 1 := by
  have heq : (cayleyCartan h𝔥.1 hUV).toSubmodule ⊓ R.pSpace =
      (𝔥.toSubmodule ⊓ R.pSpace) ⊔ Submodule.span ℝ {V} := by
    apply le_antisymm
    · intro X hX
      obtain ⟨hX, hXp⟩ := Submodule.mem_inf.mp hX
      obtain ⟨Z, -, b, rfl⟩ := (mem_cayleyCartan h𝔥.1 hUV).mp hX
      have hZp : (Z : R.lieAlgebra) ∈ R.pSpace := by
        have h' := R.pSpace.sub_mem hXp (R.pSpace.smul_mem b hUV.2.1)
        rwa [add_sub_cancel_right] at h'
      exact Submodule.mem_sup.mpr ⟨Z, Submodule.mem_inf.mpr ⟨Z.2, hZp⟩, b • V,
        Submodule.mem_span_singleton.mpr ⟨b, rfl⟩, rfl⟩
    · intro X hX
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hX
      obtain ⟨hy, hyp⟩ := Submodule.mem_inf.mp hy
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
      exact Submodule.mem_inf.mpr ⟨(mem_cayleyCartan h𝔥.1 hUV).mpr
        ⟨⟨y, hy⟩, root_eq_zero_of_mem_pSpace h𝔥 hα ⟨y, hy⟩ hyp, b, rfl⟩,
        R.pSpace.add_mem hyp (R.pSpace.smul_mem b hUV.2.1)⟩
  have hVn : V ∉ 𝔥.toSubmodule ⊓ R.pSpace :=
    fun h => not_mem_cartan_right h𝔥.1 hα hUV (Submodule.mem_inf.mp h).1
  have hle : Module.finrank ℝ R.lieSplitComponent ≤
      Module.finrank ℝ ↥(𝔥.toSubmodule ⊓ R.pSpace) :=
    Submodule.finrank_mono (le_inf (R.lieSplitComponent_le_of_isCartanSubalgebra h𝔥.1)
      fun Z hZ => (R.mem_lieSplitComponent.mp hZ).1)
  unfold splitRank
  rw [heq, finrank_sup_span_singleton_of_not_mem hVn]
  omega

/-! ### `V` and `κ(Y) = Y − Im α(Y) T` in `𝔥' ∩ ⁰𝔤` -/

/-- `V = [U, T₀]` for `Im α(T₀) = 1` is a bracket, so it lies in the Lie algebra of `⁰G`. -/
theorem right_mem_lieZeroGroup (hα : R.IsImaginaryCartanRoot 𝔥 α)
    (hUV : R.IsNoncompactCartanRootPlane α U V) : V ∈ R.lieZeroGroup := by
  obtain ⟨T₀, hT₀⟩ := exists_root_im_eq_one hα
  have h := (hUV.2.2.2.1 T₀).1
  rw [hT₀, neg_smul, one_smul] at h
  have hV : V = ⁅U, (T₀ : R.lieAlgebra)⁆ := by rw [← lie_skew, h, neg_neg]
  rw [hV]
  exact lie_mem_lieZeroGroup _ _

theorem right_mem_cartanZeroLieAlgebra_cayleyCartan (hh : R.IsCartanSubalgebra 𝔥)
    (hα : R.IsImaginaryCartanRoot 𝔥 α) (hUV : R.IsNoncompactCartanRootPlane α U V) :
    (V : 𝔸) ∈ R.cartanZeroLieAlgebra (cayleyCartan hh hUV) :=
  Submodule.mem_inf.mpr ⟨⟨⟨V, mem_cayleyCartan_right hh hUV⟩, rfl⟩,
    coe_mem_zeroGroupLieAlgebra (right_mem_lieZeroGroup hα hUV)⟩

/-- `Y − Im α(Y) T ∈ 𝔥' ∩ ⁰𝔤` for `Y ∈ 𝔥 ∩ ⁰𝔤` and `T ∈ 𝔥 ∩ ⁰𝔤` with `Im α(T) = 1`. -/
theorem sub_im_smul_mem_cartanZeroLieAlgebra_cayleyCartan (hh : R.IsCartanSubalgebra 𝔥)
    (hα : R.IsImaginaryCartanRoot 𝔥 α) (hUV : R.IsNoncompactCartanRootPlane α U V)
    {T : R.cartanZeroLieAlgebra 𝔥} (hT : (α (R.cartanZeroToCartan 𝔥 T)).im = 1)
    (Y : R.cartanZeroLieAlgebra 𝔥) :
    (Y : 𝔸) - (α (R.cartanZeroToCartan 𝔥 Y)).im • (T : 𝔸) ∈
      R.cartanZeroLieAlgebra (cayleyCartan hh hUV) := by
  set cY := R.cartanZeroToCartan 𝔥 Y
  set cT := R.cartanZeroToCartan 𝔥 T
  refine Submodule.mem_inf.mpr ⟨⟨⟨((cY - (α cY).im • cT : 𝔥) : R.lieAlgebra),
    mem_cayleyCartan_of_root_eq_zero hh hUV (root_sub_im_smul_eq_zero hα hT cY)⟩, ?_⟩, ?_⟩
  · change R.cartanInclusion 𝔥 (cY - (α cY).im • cT) = _
    rw [map_sub, map_smul, cartanInclusion_cartanZeroToCartan, cartanInclusion_cartanZeroToCartan]
  · exact Submodule.sub_mem _ (Submodule.mem_inf.mp Y.2).2
      (Submodule.smul_mem _ _ (Submodule.mem_inf.mp T.2).2)

/-- **The projection** `κ(Y) = Y − Im α(Y) T` of `𝔥 ∩ ⁰𝔤` to `𝔥' ∩ ⁰𝔤`. -/
def cayleyProjection (hh : R.IsCartanSubalgebra 𝔥) (hα : R.IsImaginaryCartanRoot 𝔥 α)
    (hUV : R.IsNoncompactCartanRootPlane α U V) {T : R.cartanZeroLieAlgebra 𝔥}
    (hT : (α (R.cartanZeroToCartan 𝔥 T)).im = 1) :
    R.cartanZeroLieAlgebra 𝔥 →ₗ[ℝ] R.cartanZeroLieAlgebra (cayleyCartan hh hUV) :=
  LinearMap.codRestrict _ ((R.cartanZeroLieAlgebra 𝔥).subtype -
      (Complex.imLm ∘ₗ α ∘ₗ R.cartanZeroToCartan 𝔥).smulRight (T : 𝔸))
    (fun Y => sub_im_smul_mem_cartanZeroLieAlgebra_cayleyCartan hh hα hUV hT Y)

theorem coe_cayleyProjection (hh : R.IsCartanSubalgebra 𝔥) (hα : R.IsImaginaryCartanRoot 𝔥 α)
    (hUV : R.IsNoncompactCartanRootPlane α U V) {T : R.cartanZeroLieAlgebra 𝔥}
    (hT : (α (R.cartanZeroToCartan 𝔥 T)).im = 1) (Y : R.cartanZeroLieAlgebra 𝔥) :
    (cayleyProjection hh hα hUV hT Y : 𝔸) =
      (Y : 𝔸) - (α (R.cartanZeroToCartan 𝔥 Y)).im • (T : 𝔸) :=
  rfl

/-! ### The Cartan subgroup of `𝔥'` -/

/-- An element `s` of the Cartan subgroup of `𝔥` with `ξ_α(s) = 1` fixes the root plane, hence
lies in the Cartan subgroup of `𝔥'`. -/
theorem mem_cartanSubgroup_cayleyCartan (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hα : R.IsImaginaryCartanRoot 𝔥 α) (hUV : R.IsNoncompactCartanRootPlane α U V)
    (s : R.cartanSubgroup 𝔥) (hs : ((R.cartanRootCharacter 𝔥 α s : ℂˣ) : ℂ) = 1) :
    (s : R.zeroGroup) ∈ R.cartanSubgroup (cayleyCartan h𝔥.1 hUV) := by
  intro X hX
  obtain ⟨Z, -, b, rfl⟩ := (mem_cayleyCartan h𝔥.1 hUV).mp hX
  have hZ : R.adjoint ((s : R.zeroGroup) : G) Z = Z := s.2 Z Z.2
  have hAd := complexAdjoint_eq_cartanRootCharacter_smul h𝔥 hα.1 s
    (rootPlane_mem_cartanRootSpace hα hUV.2.2.2.1)
  rw [hs, one_smul, map_add, complexAdjoint_tmul, complexAdjoint_tmul] at hAd
  have hV : R.adjoint ((s : R.zeroGroup) : G) V = V := by
    have h := congrArg R.complexIm hAd
    simpa [complexIm_tmul] using h
  rw [map_add, map_smul, hZ, hV]


/-! ### Imaginary roots of `𝔥'` at a point of the wall of `α` alone -/

theorem smul_lie_complexLieAlgebra (z : ℂ) (X Y : R.complexLieAlgebra) :
    ⁅z • X, Y⁆ = z • ⁅X, Y⁆ :=
  smul_lie (R := ℂ) z X Y

/-- `Y ↦ Y − Im α(Y) T₀`, from `𝔥` onto `ker α ⊆ 𝔥'`, for `Im α(T₀) = 1`. -/
def cayleyKernelProjection (hh : R.IsCartanSubalgebra 𝔥) (hα : R.IsImaginaryCartanRoot 𝔥 α)
    (hUV : R.IsNoncompactCartanRootPlane α U V) {T₀ : 𝔥} (hT₀ : (α T₀).im = 1) :
    𝔥 →ₗ[ℝ] cayleyCartan hh hUV where
  toFun Y := ⟨(Y : R.lieAlgebra) - (α Y).im • (T₀ : R.lieAlgebra),
    mem_cayleyCartan_of_root_eq_zero hh hUV (root_sub_im_smul_eq_zero hα hT₀ Y)⟩
  map_add' Y Y' := Subtype.ext (by
    change ((Y : R.lieAlgebra) + (Y' : R.lieAlgebra)) - (α (Y + Y')).im • (T₀ : R.lieAlgebra) =
      ((Y : R.lieAlgebra) - (α Y).im • (T₀ : R.lieAlgebra)) +
        ((Y' : R.lieAlgebra) - (α Y').im • (T₀ : R.lieAlgebra))
    rw [map_add, Complex.add_im, add_smul]
    abel)
  map_smul' r Y := Subtype.ext (by
    change r • (Y : R.lieAlgebra) - (α (r • Y)).im • (T₀ : R.lieAlgebra) =
      r • ((Y : R.lieAlgebra) - (α Y).im • (T₀ : R.lieAlgebra))
    rw [map_smul, Complex.smul_im, smul_eq_mul, smul_sub, smul_smul])

theorem coe_cayleyKernelProjection (hh : R.IsCartanSubalgebra 𝔥)
    (hα : R.IsImaginaryCartanRoot 𝔥 α) (hUV : R.IsNoncompactCartanRootPlane α U V) {T₀ : 𝔥}
    (hT₀ : (α T₀).im = 1) (Y : 𝔥) :
    ((cayleyKernelProjection hh hα hUV hT₀ Y : cayleyCartan hh hUV) : R.lieAlgebra) =
      ((Y - (α Y).im • T₀ : 𝔥) : R.lieAlgebra) :=
  rfl

/-- **No imaginary root of `𝔥'` is singular at a point of the wall of `α` alone**: let `s` lie in
the Cartan subgroups of `𝔥` and of `𝔥'`, with `ξ_β(s) ≠ 1` for the roots `β ≠ ±α` of a positive
system for `𝔥`. Then `ξ_{β'}(s) ≠ 1` for every imaginary root `β'` of `𝔥'`. -/
theorem cartanRootCharacter_cayleyCartan_ne_one (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hα : R.IsImaginaryCartanRoot 𝔥 α) (hUV : R.IsNoncompactCartanRootPlane α U V)
    {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P) (s : R.cartanSubgroup 𝔥)
    (hs : ∀ β ∈ P, β ≠ α → β ≠ -α → ((R.cartanRootCharacter 𝔥 β s : ℂˣ) : ℂ) ≠ 1)
    (s' : R.cartanSubgroup (cayleyCartan h𝔥.1 hUV)) (hss' : (s' : R.zeroGroup) = s)
    {β' : cayleyCartan h𝔥.1 hUV →ₗ[ℝ] ℂ}
    (hβ' : R.IsImaginaryCartanRoot (cayleyCartan h𝔥.1 hUV) β') :
    ((R.cartanRootCharacter (cayleyCartan h𝔥.1 hUV) β' s' : ℂˣ) : ℂ) ≠ 1 := by
  intro hξ
  have hh : R.IsCartanSubalgebra 𝔥 := h𝔥.1
  have h𝔥' : R.IsThetaStableCartan (cayleyCartan h𝔥.1 hUV) :=
    isThetaStableCartan_cayleyCartan h𝔥 hα hUV
  obtain ⟨E, hE, hE0⟩ := (Submodule.ne_bot_iff _).mp hβ'.1.2
  -- `Ad(s)` fixes the root vector `E` of `β'`
  have hsE : R.complexAdjoint ((s : R.zeroGroup) : G) E = E := by
    have h := complexAdjoint_eq_cartanRootCharacter_smul h𝔥' hβ'.1 s' hE
    rw [hξ, one_smul, hss'] at h
    exact h
  have hmem (Z : 𝔥) (hZ : α Z = 0) : (Z : R.lieAlgebra) ∈ cayleyCartan h𝔥.1 hUV :=
    mem_cayleyCartan_of_root_eq_zero h𝔥.1 hUV hZ
  by_cases hB : ∀ (Z : 𝔥) (hZ : α Z = 0), β' ⟨Z, hmem Z hZ⟩ = 0
  · -- `β'` vanishes on `ker α` and on `V ∈ 𝔭`, hence on `𝔥'`
    apply hβ'.1.1
    have hV : β' ⟨V, mem_cayleyCartan_right h𝔥.1 hUV⟩ = 0 :=
      Complex.ext (hβ'.2 _) (cartanRoot_im_eq_zero_of_mem_pSpace h𝔥' hβ'.1 _ hUV.2.1)
    refine LinearMap.ext fun X => ?_
    obtain ⟨Z, hZ, b, hX⟩ := (mem_cayleyCartan h𝔥.1 hUV).mp X.2
    have hX' : X = ⟨Z, hmem Z hZ⟩ + b • ⟨V, mem_cayleyCartan_right h𝔥.1 hUV⟩ := Subtype.ext hX
    rw [hX', map_add, map_smul, hB Z hZ, hV, smul_zero, add_zero, LinearMap.zero_apply]
  push Not at hB
  obtain ⟨Z₀, hZ₀, hβZ₀⟩ := hB
  obtain ⟨T₀, hT₀⟩ := exists_root_im_eq_one hα
  -- the joint eigenspace `W` of `Ad(s)` and of `ad(1 ⊗ Y)`, `Y ∈ 𝔥 ∩ 𝔥'`, containing `E`
  let W : Submodule ℂ R.complexLieAlgebra :=
    LinearMap.ker ((R.complexAdjoint ((s : R.zeroGroup) : G)).toLinearEquiv.toLinearMap -
        LinearMap.id) ⊓
      ⨅ (Y : cayleyCartan h𝔥.1 hUV) (_ : (Y : R.lieAlgebra) ∈ 𝔥), LinearMap.ker
        (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) -
          β' Y • LinearMap.id)
  have mem_W {X : R.complexLieAlgebra} : X ∈ W ↔
      R.complexAdjoint ((s : R.zeroGroup) : G) X = X ∧
        ∀ Y : cayleyCartan h𝔥.1 hUV, (Y : R.lieAlgebra) ∈ 𝔥 →
          ⁅(1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra), X⁆ = β' Y • X := by
    simp [W, Submodule.mem_iInf, sub_eq_zero]
  have hEW : E ∈ W := mem_W.mpr ⟨hsE, fun Y _ => (R.mem_cartanRootSpace _).mp hE Y⟩
  -- `ad(1 ⊗ T₀)` preserves `W`
  let D := LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (T₀ : R.lieAlgebra))
  have hDW : ∀ X ∈ W, D X ∈ W := by
    intro X hX
    obtain ⟨hX1, hX2⟩ := mem_W.mp hX
    refine mem_W.mpr ⟨?_, fun Y hY => ?_⟩
    · have h : R.complexAdjoint ((s : R.zeroGroup) : G) (D X) =
          D (R.complexAdjoint ((s : R.zeroGroup) : G) X) :=
        LinearMap.congr_fun (commute_complexAdjoint_ad_tmul s T₀).eq X
      rw [h, hX1]
    · have hc : ⁅(1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra), D X⁆ =
          D ⁅(1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra), X⁆ :=
        LinearMap.congr_fun
          (commute_ad_tmul (R.isLieAbelian_of_isCartanSubalgebra hh) ⟨Y, hY⟩ T₀).eq X
      rw [hc, hX2 Y hY, map_smul]
  -- a joint eigenvector `E₁` of `ad(1 ⊗ T₀)` in `W`
  have : Nontrivial W := ⟨⟨⟨E, hEW⟩, 0, fun h => hE0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (D.restrict hDW)
  obtain ⟨E₁, hE₁⟩ := hc.exists_hasEigenvector
  have hE₁D : ⁅(1 : ℂ) ⊗ₜ[ℝ] (T₀ : R.lieAlgebra), (E₁ : R.complexLieAlgebra)⁆ =
      c • (E₁ : R.complexLieAlgebra) :=
    congrArg Subtype.val hE₁.apply_eq_smul
  have hE₁0 : (E₁ : R.complexLieAlgebra) ≠ 0 := fun h =>
    (Module.End.hasEigenvector_iff.mp hE₁).2 (Subtype.ext h)
  obtain ⟨hE₁s, hE₁Y⟩ := mem_W.mp E₁.2
  -- `E₁` is a root vector of the root `γ = β' ∘ π + Im α · c` of `𝔥`
  let π := cayleyKernelProjection hh hα hUV hT₀
  let γ : 𝔥 →ₗ[ℝ] ℂ := β' ∘ₗ π + (Complex.imLm ∘ₗ α).smulRight c
  have hγY (Y : 𝔥) : γ Y = β' (π Y) + ((α Y).im : ℂ) * c := by
    simp [γ, Complex.real_smul]
  have hT₀tmul (a : ℝ) : (1 : ℂ) ⊗ₜ[ℝ] (a • (T₀ : R.lieAlgebra)) =
      (a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (T₀ : R.lieAlgebra)) := by
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul,
      mul_one]
  have hE₁root : (E₁ : R.complexLieAlgebra) ∈ R.cartanRootSpace 𝔥 γ := by
    refine (R.mem_cartanRootSpace 𝔥).mpr fun Y => ?_
    have hsplit : (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra) =
        (1 : ℂ) ⊗ₜ[ℝ] ((π Y : cayleyCartan h𝔥.1 hUV) : R.lieAlgebra) +
          ((α Y).im : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (T₀ : R.lieAlgebra)) := by
      rw [← hT₀tmul, ← TensorProduct.tmul_add]
      congr 1
      change (Y : R.lieAlgebra) =
        ((Y : R.lieAlgebra) - (α Y).im • (T₀ : R.lieAlgebra)) + (α Y).im • (T₀ : R.lieAlgebra)
      rw [sub_add_cancel]
    rw [hsplit, add_lie, smul_lie_complexLieAlgebra, hE₁Y (π Y) (Y - (α Y).im • T₀).2, hE₁D, smul_smul, ← add_smul,
      hγY]
  have hγZ₀ : γ Z₀ ≠ 0 := by
    have hπ : π Z₀ = ⟨Z₀, hmem Z₀ hZ₀⟩ := Subtype.ext (by
      change (Z₀ : R.lieAlgebra) - (α Z₀).im • (T₀ : R.lieAlgebra) = Z₀
      rw [hZ₀, Complex.zero_im, zero_smul, sub_zero])
    rw [hγY, hπ, hZ₀, Complex.zero_im, Complex.ofReal_zero, zero_mul, add_zero]
    exact hβZ₀
  have hγ : R.IsCartanRoot 𝔥 γ :=
    ⟨fun h => hγZ₀ (by rw [h, LinearMap.zero_apply]),
      (Submodule.ne_bot_iff _).mpr ⟨E₁, hE₁root, hE₁0⟩⟩
  have hγα : γ ≠ α := fun h => hγZ₀ (by rw [h, hZ₀])
  have hγnα : γ ≠ -α := fun h => hγZ₀ (by rw [h, LinearMap.neg_apply, hZ₀, neg_zero])
  -- `Ad(s)` fixes `E₁`, so `ξ_γ(s) = 1`, against the choice of `s`
  have hξγ : ((R.cartanRootCharacter 𝔥 γ s : ℂˣ) : ℂ) = 1 :=
    cartanRootCharacter_eq_one_of_fixed (R.finrank_cartanRootSpace_eq_one h𝔥 hγ) s hE₁root hE₁0
      hE₁s
  rcases (hP.1 γ).mp hγ with hγP | hγP
  · exact hs γ hγP hγα hγnα hξγ
  · apply hs (-γ) hγP (fun h => hγnα (by rw [← h, neg_neg])) (fun h => hγα (neg_inj.mp h))
    rw [cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan h𝔥) γ s,
      Units.val_inv_eq_inv_val, hξγ, inv_one]

end Langlands.RealReductive.RealReductiveGroup
