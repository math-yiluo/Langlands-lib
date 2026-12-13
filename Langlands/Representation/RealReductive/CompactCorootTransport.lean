import Langlands.Algebra.HarishChandra.RegularCorootOrbit
import Langlands.Representation.RealReductive.CartanRealRootDescent
import Langlands.Representation.RealReductive.CompactCartanRootOperators
import Langlands.Representation.RealReductive.CompactCartanSingularSimpleRoot

/-! # Evaluation on normalized coroots after changing Cartans -/
noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Langlands.Algebra.LieEnvelopingEquiv
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open private rootPairing_self_pos from Langlands.Representation.RealReductive.CompactCartanRhoDominance
open private rootSpace_eq_span_of_ne_zero from
  Langlands.Representation.RealReductive.CompactCartanKRootBasis
open private complex_smul_lie complex_lie_smul from
  Langlands.Representation.RealReductive.CartanRootMultiplicity
open private rootReflectionGroup_lift from Langlands.Algebra.HarishChandra.RootReflectionGroupFiniteProof

universe u v i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "W" => rootReflectionGroup H
local notation "e𝔤" => LieEnvelopingEquiv.complex R.expChartLieEquiv
local notation "eH" => LieEquiv.lieSubalgebraMap (R.complexCartanSubalgebra 𝔱) e𝔤
variable {𝔟 : LieSubalgebra ℝ R.lieAlgebra}
local notation "L" => R.complexLieAlgebra
local notation "K" => R.complexCartanSubalgebra 𝔟
local notation "B" => (𝔟 →ₗ[ℝ] ℂ)

/-- All evaluations at a normalized coroot are obtained by evaluating
at a single compact coroot, simultaneously for every compact parameter. -/
def IsCompactCorootTransport {M : Type*} [LieRing M] [LieAlgebra ℂ M]
    {J : LieSubalgebra ℂ M} (F : B → J →ₗ[ℂ] ℂ) : Prop :=
  ∀ α h, IsNormalizedCoroot α h → ∃ β, R.IsRoot 𝔟 β ∧
    ∀ ν, F ν h = R.complexCartanForm ν (R.compactCartanCorootElement β)

set_option maxHeartbeats 600000 in
theorem isCompactCorootTransport_complexCartanForm (h𝔟 : R.IsCompactCartan 𝔟) :
    R.IsCompactCorootTransport (𝔟 := 𝔟) R.complexCartanForm := by
  rintro α h ⟨e, f, he, hf, hef, hh⟩
  let b := ((α.restrictScalars ℝ).comp
    ((complexifiedLieSubalgebraEquiv 𝔟).toLinearEquiv.toLinearMap.restrictScalars ℝ |>.comp
      (TensorProduct.mk ℝ ℂ 𝔟 1)))
  have hb (X : 𝔟) : b X = α (R.complexCartanOne X) := rfl
  have hb0 : b ≠ 0 := by
    intro h0
    have heq : α = 0 := by
      apply R.complexCartan_ext
      intro X
      rw [← hb, h0]
      rfl
    simp [heq] at hh
  have hh0 : (h : L) ≠ 0 := by
    intro h0
    have : h = 0 := Subtype.ext h0
    simp [this] at hh
  have he0 : e ≠ 0 := fun he0 => hh0 (by rw [← hef, he0, zero_lie])
  have hf0 : f ≠ 0 := fun hf0 => hh0 (by rw [← hef, hf0, lie_zero])
  have he' : e ∈ R.rootSpace 𝔟 b := by
    rw [LieModule.mem_weightSpace] at he
    exact (R.mem_rootSpace 𝔟).mpr fun X => he (R.complexCartanOne X)
  have hf' : f ∈ R.rootSpace 𝔟 (-b) := by
    rw [LieModule.mem_weightSpace] at hf
    exact (R.mem_rootSpace 𝔟).mpr fun X => hf (R.complexCartanOne X)
  have hroot : R.IsRoot 𝔟 b := ⟨hb0, (Submodule.ne_bot_iff _).mpr ⟨e, he', he0⟩⟩
  obtain ⟨E, hE, F, hF, hEF⟩ := R.exists_bracket_eq_corootVector h𝔟 hroot
  change E ∈ R.rootSpace 𝔟 b at hE
  change F ∈ R.rootSpace 𝔟 (-b) at hF
  rw [rootSpace_eq_span_of_ne_zero R h𝔟 hb0 he' he0, Submodule.mem_span_singleton] at hE
  rw [rootSpace_eq_span_of_ne_zero R h𝔟 (neg_ne_zero.mpr hb0) hf' hf0,
    Submodule.mem_span_singleton] at hF
  obtain ⟨a, rfl⟩ := hE
  obtain ⟨c, rfl⟩ := hF
  rw [complex_smul_lie R, complex_lie_smul R, hef, smul_smul] at hEF
  let Z := R.corootVector 𝔟 b
  have hZ : (a*c) • h = R.complexCartanOne Z := Subtype.ext hEF
  have hbZ : b Z ≠ 0 := fun he => (rootPairing_self_pos R h𝔟 hroot).ne'
    (show (b Z).im = 0 by rw [he, Complex.zero_im])
  have heq : R.compactCartanCorootElement b = h := by
    change (2 / b Z) • R.complexCartanOne Z = h
    rw [← hZ, smul_smul, show 2 / b Z * (a*c) = 1 from ?_, one_smul]
    rw [div_mul_eq_mul_div, div_eq_iff hbZ, one_mul, hb, ← hZ, map_smul,
      smul_eq_mul, hh, mul_comm]
  exact ⟨b, hroot, fun ν => by rw [heq]⟩

variable {R}

theorem IsCompactCorootTransport.pullback {M N : Type*} [LieRing M] [LieAlgebra ℂ M]
    [LieRing N] [LieAlgebra ℂ N] {J : LieSubalgebra ℂ M} {J' : LieSubalgebra ℂ N}
    {F : B → J →ₗ[ℂ] ℂ} (ht : R.IsCompactCorootTransport F)
    (E : N ≃ₗ⁅ℂ⁆ M) (T : J' ≃ₗ[ℂ] J) (hE : ∀ y : J', E (y : N) = (T y : M))
    {G' : B → J' →ₗ[ℂ] ℂ} (hG : ∀ ν y, G' ν y = F ν (T y)) : R.IsCompactCorootTransport G' := by
  intro α h ha
  obtain ⟨b, hb, he⟩ := ht _ _ (ha.map E T hE)
  exact ⟨b, hb, fun ν => (hG ν h).trans (he ν)⟩

theorem IsCompactCorootTransport.regular {M : Type*} [LieRing M] [LieAlgebra ℂ M]
    {J : LieSubalgebra ℂ M} {F : B → J →ₗ[ℂ] ℂ} (ht : R.IsCompactCorootTransport F)
    (h𝔟 : R.IsCompactCartan 𝔟) {ν : B} (hr : R.IsRegularParameter 𝔟 ν)
    (hi : ∀ X, (ν X).re = 0) : IsRealCorootRegular (F ν) := by
  intro α h ha
  obtain ⟨b, hb, he⟩ := ht α h ha
  refine ⟨_, ?_, (he ν).trans (R.compactCartanForm_corootElement h𝔟 hb hi)⟩
  rw [R.compactCartanCorootEvaluation_apply]
  exact mul_ne_zero (div_ne_zero (by norm_num) (rootPairing_self_pos R h𝔟 hb).ne') (hr b hb)

theorem IsCompactCorootTransport.weyl {M : Type*} [LieRing M] [LieAlgebra ℂ M]
    [FiniteDimensional ℂ M] {J : LieSubalgebra ℂ M} {F : B → J →ₗ[ℂ] ℂ}
    (ht : R.IsCompactCorootTransport F) (hJ : IsSplitCartan J) (w : rootReflectionGroup J) :
    R.IsCompactCorootTransport fun ν => w.val (F ν) := by
  let : IsLieAbelian J := hJ.isLieAbelian
  obtain ⟨E, T, hE, hT, _⟩ := rootReflectionGroup_lift w
  exact ht.pullback E T hE (fun ν => hT (F ν))

theorem IsCompactCorootTransport.slice {τ : B →ₗ[ℂ] (𝔱 →ₗ[ℝ] ℂ)}
    (ht : R.IsCompactCorootTransport fun ν => R.complexCartanForm (τ ν)) :
    R.IsCompactCorootTransport fun ν => R.cartanSliceForm 𝔱 (τ ν) := by
  apply ht.pullback (e𝔤).symm (eH).symm.toLinearEquiv
  · intro y
    obtain ⟨x, rfl⟩ := (eH).surjective y
    change (e𝔤).symm ((e𝔤) (x : L)) = ((eH).symm ((eH) x) : L)
    rw [LieEquiv.symm_apply_apply, LieEquiv.symm_apply_apply]
  · intro ν y
    obtain ⟨x, rfl⟩ := (eH).surjective y
    change R.cartanSliceForm 𝔱 (τ ν) ((eH) x) = R.complexCartanForm (τ ν) ((eH).symm ((eH) x))
    rw [LieEquiv.symm_apply_apply, R.cartanSliceForm_apply_transport]

variable (R)

set_option maxHeartbeats 850000 in
theorem exists_cartanWeightTransport_with_coroots (hR : R.IsInnerType)
    (h𝔟 : R.IsCompactCartan 𝔟) {Δ : Set B} (hΔ : R.IsPositiveSystem 𝔟 Δ)
    (h𝔱 : R.IsThetaStableCartan 𝔱) {V : Type i} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ∃ τ, R.IsCartanWeightTransport h𝔟 hΔ h𝔱.1 d τ ∧
      R.IsCompactCorootTransport fun ν => R.complexCartanForm (τ ν) := by
  induction 𝔱 using WellFounded.induction (measure (fun h : LieSubalgebra ℝ R.lieAlgebra =>
      Module.finrank ℝ ↥(h.toSubmodule ⊓ R.pSpace))).wf with
  | h t ih =>
    by_cases hc : R.IsCompactCartan t
    · obtain ⟨k, hk⟩ := R.exists_conjSubalgebra_eq_of_isCompactCartan hc h𝔟
      let E := R.complexAdjoint k
      have hm := R.complexCartanSubalgebra_map_adjoint hk
      let T := E.ofSubalgebras (R.complexCartanSubalgebra t) K hm
      refine ⟨_, R.isCartanWeightTransport_pullback h𝔟 hΔ h𝔟.1 hc.1
        (R.isCartanWeightTransport_id h𝔟 hΔ d) E hm (hR k) ?_, ?_⟩
      · intro z
        apply Subtype.ext
        exact innerTypeEnvelopingCenter A G R hR k z.val z.property
      · refine (R.isCompactCorootTransport_complexCartanForm h𝔟).pullback E T.toLinearEquiv
          (fun _ => rfl) ?_
        intro ν y
        exact LinearMap.congr_fun (R.complexCartanForm_pullback T ν) y
    obtain ⟨α, hα⟩ := R.exists_realCartanRoot_of_not_compact h𝔟 h𝔱 hc
    obtain ⟨P⟩ := R.nonempty_realCartanRootTriple h𝔱 hα
    obtain ⟨τ, hτ, hp⟩ := ih (P.inverseCayleyCartan h𝔱.1)
      (Nat.lt_of_succ_le (P.finrank_inverseCayleyCartan_splitPart h𝔱).le)
      (P.isThetaStableCartan_inverseCayleyCartan h𝔱)
    refine ⟨_, R.isCartanWeightTransport_inverseCayley h𝔟 hΔ h𝔱.1 P hτ, ?_⟩
    let E := R.complexExpAdjoint ((Real.pi / 2 : ℂ) • P.rotationGenerator)
    let T := P.inverseCayleyComplexEquiv h𝔱.1
    refine hp.pullback E T.toLinearEquiv (fun _ => rfl) ?_
    intro ν y
    exact LinearMap.congr_fun (R.complexCartanForm_pullback T (τ ν)) y

variable {R}

theorem IsCompactCorootTransport.injective {τ : B →ₗ[ℂ] (𝔱 →ₗ[ℝ] ℂ)}
    (ht : R.IsCompactCorootTransport fun ν => R.complexCartanForm (τ ν))
    (h𝔟 : R.IsCompactCartan 𝔟) (h𝔱 : R.IsCartanSubalgebra 𝔱) {ν : B}
    (hr : R.IsRegularParameter 𝔟 ν) (hi : ∀ X, (ν X).re = 0) :
    Function.Injective fun w : W => w.val (R.cartanSliceForm 𝔱 (τ ν)) :=
  (ht.slice.regular h𝔟 hr hi).injective (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱)

/-- A common Weyl translate of two dominant parameters preserves the weak
sign implication on every normalized coroot. -/
theorem IsCompactCorootTransport.sign {τ : B →ₗ[ℂ] (𝔱 →ₗ[ℝ] ℂ)}
    (ht : R.IsCompactCorootTransport fun ν => R.complexCartanForm (τ ν))
    (h𝔟 : R.IsCompactCartan 𝔟) (h𝔱 : R.IsCartanSubalgebra 𝔱) {Δ : Set B}
    (hΔ : R.IsPositiveSystem 𝔟 Δ) {ν μ : B}
    (hd : R.IsDominant 𝔟 Δ ν) (hd' : R.IsDominant 𝔟 Δ μ)
    (hi : ∀ X, (ν X).re = 0) (hi' : ∀ X, (μ X).re = 0)
    (w : W) {α : H →ₗ[ℂ] ℂ} {h : H} (ha : IsNormalizedCoroot α h)
    (hn : (w.val (R.cartanSliceForm 𝔱 (τ ν)) h).re < 0) :
    (w.val (R.cartanSliceForm 𝔱 (τ μ)) h).re ≤ 0 := by
  obtain ⟨b, hb, he⟩ := ht.slice.weyl (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱) w α h ha
  have hp := div_pos (show (0 : ℝ) < 2 by norm_num) (rootPairing_self_pos R h𝔟 hb)
  rw [he ν, R.compactCartanForm_corootElement h𝔟 hb hi, Complex.ofReal_re,
    R.compactCartanCorootEvaluation_apply] at hn
  rw [he μ, R.compactCartanForm_corootElement h𝔟 hb hi', Complex.ofReal_re,
    R.compactCartanCorootEvaluation_apply]
  rcases R.mem_or_neg_mem_of_isPositiveSystem h𝔟 hΔ hb with h | h
  · exact (hn.not_ge (mul_nonneg hp.le (hd b h))).elim
  · apply mul_nonpos_of_nonneg_of_nonpos hp.le
    have hl := hd' _ h
    simpa only [R.rootPairing_eq_im_apply_corootVector 𝔟 h𝔟.1, LinearMap.neg_apply,
      Complex.neg_im, neg_nonneg] using hl

end Langlands.RealReductive.RealReductiveGroup
