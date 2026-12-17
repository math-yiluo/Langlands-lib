import Langlands.Representation.RealReductive.VoganBottomStability
import Langlands.Representation.RealReductive.VoganGradingZero

/-! # Separation of compact bottoms by the spectrum on the inducing type -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open VoganLieResolution
open scoped TensorProduct
open private VoganCompactType.no_jordan from Langlands.Representation.RealReductive.VoganCompactDifferential
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w w'
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCompactType
variable (τ : VoganCompactType.{u,v,w} R) (X : R.realKAlgebra)
local notation "D" => τ.compactDifferential X
local notation "T" => τ.module.lieAction (R.compactTmul Complex.I X)

private theorem differential_eigen_of_pow (a : ℂ) (n : ℕ) (x : τ.module.Space)
    (hn : ((D - a • 1) ^ n) x = 0) : (D - a • 1) x = 0 := by
  induction n generalizing x with
  | zero => rw [pow_zero,Module.End.one_apply] at hn; rw [hn,map_zero]
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply] at hn
    have h := ih _ hn
    by_cases hz : (D - a • 1) x = 0
    · exact hz
    have ha := τ.differential_eigen_re X (a := a) hz (by simpa [sub_eq_zero] using h)
    exact VoganCompactType.no_jordan τ X a ha x h

/-- On a stable subspace the strict bound can be checked on ordinary eigenvectors. -/
theorem le_lowerSpectrum (U : Submodule ℂ τ.module.Space) (t : ℝ)
    (hs : ∀ x ∈ U, T x ∈ U)
    (hb : ∀ x ∈ U, x ≠ 0 → ∀ a : ℂ, T x = a • x → a.re < t) : U ≤ lowerSpectrum (T) t := by
  let := τ.finite
  have he : T = Complex.I • D := by
    have hi : R.compactTmul Complex.I X = Complex.I • R.compactTmul 1 X := by
      apply Subtype.ext
      change Complex.I ⊗ₜ[ℝ] X.val = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] X.val)
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [hi,map_smul]; rfl
  have hd (x) (hx : x ∈ U) : D x ∈ U := by
    have h := U.smul_mem Complex.I⁻¹ (hs x hx)
    rwa [he,LinearMap.smul_apply,inv_smul_smul₀ Complex.I_ne_zero] at h
  have hle : (⊤ : Submodule ℂ U) ≤ (lowerSpectrum (T) t).comap U.subtype := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top ((D).restrict hd)]
    refine iSup_le fun a x hx => ?_
    change x ∈ Module.End.genEigenspace ((D).restrict hd) a ⊤ at hx
    rw [Module.End.genEigenspace_restrict] at hx
    obtain ⟨n,hn⟩ := (Module.End.mem_maxGenEigenspace D a x.val).mp hx
    change x.val ∈ lowerSpectrum (T) t
    by_cases hz : x.val = 0
    · rw [hz]; exact Submodule.zero_mem _
    have ha : D x.val = a • x.val := by
      simpa [sub_eq_zero] using τ.differential_eigen_of_pow X a n x.val hn
    have hi : T x.val = (Complex.I * a) • x.val := by rw [he,LinearMap.smul_apply,ha,mul_smul]
    exact Submodule.mem_iSup_of_mem (⟨_,hb _ x.property hz _ hi⟩ : {c : ℂ // c.re < t})
      (Module.End.mem_eigenspace_iff.mpr hi)
  exact fun x hx => hle (show (⟨x,hx⟩ : U) ∈ (⊤ : Submodule ℂ U) from trivial)
end VoganCompactType

namespace VoganThetaParabolic
variable {Q : VoganThetaParabolic R} {γ : VoganCharacterData R}
  {μ μ' : VoganCompactType.{u,v,w} Q.levi.group} {τ : VoganCompactType.{u,v,w'} R}
  {f : μ.module.Space →ₗ[ℂ] τ.module.Space} {g : μ'.module.Space →ₗ[ℂ] τ.module.Space} {z : ℂ}
local notation "Z" => γ.compactGradingPoint
local notation "Ad" => R.compactPair.ad

theorem IsTwistedIntertwiner.equivalent_of_range_eq (hf : Q.IsTwistedIntertwiner μ τ f)
    (hg : Q.IsTwistedIntertwiner μ' τ g) (hn : f ≠ 0) (hn' : g ≠ 0)
    (hr : LinearMap.range f = LinearMap.range g) : μ.IsEquivalent μ' := by
  let a := LinearEquiv.ofInjective f (hf.injective hn)
  let b := LinearEquiv.ofInjective g (hg.injective hn')
  let e := (a.trans (LinearEquiv.ofEq _ _ hr)).trans b.symm
  have he (x) : g (e x) = f x := congrArg Subtype.val (b.apply_symm_apply ((a.trans
    (LinearEquiv.ofEq _ _ hr)) x))
  apply VoganCompactType.equivalent_of_group_equiv e
  intro k x
  apply hg.injective hn'
  apply smul_right_injective _ ((Group.isUnit k).map Q.transferDeterminant).ne_zero
  dsimp only
  rw [he,hf,hg,he]

/-- The scalar at the grading point and strict inequalities at distinct aligned
conjugates, measured on the compact Levi type with the transfer twist. -/
structure BottomSpectrum (γ : VoganCharacterData R) (Q : VoganThetaParabolic R)
    (μ : VoganCompactType.{u,v,w} Q.levi.group) (z : ℂ) : Prop where
  scalar : ∀ Y, Q.compactLieInclusion Y = γ.compactGradingPoint →
    ∀ x, μ.module.lieAction Y x = (z - Q.transferTrace Y) • x
  strict : ∀ k, Aligned γ.compactGradingPoint (Ad k γ.compactGradingPoint) →
    Ad k γ.compactGradingPoint ≠ γ.compactGradingPoint → ∀ Y,
    Q.compactLieInclusion Y = Ad k γ.compactGradingPoint →
    ∀ x, x ≠ 0 → ∀ a : ℂ, μ.module.lieAction Y x = a • x → (a + Q.transferTrace Y).re < z.re

namespace BottomSpectrum
variable (hs : BottomSpectrum γ Q μ z) (h : Q.HasRootGeometry γ.cartan γ.weight)
include hs h

theorem eigenspace_eq (hf : Q.IsTwistedIntertwiner μ τ f) (hn : f ≠ 0)
    (hu : ∀ Y : R.kAlgebra, Y.val ∈ Q.ambientNilradical → ∀ x, τ.module.lieAction Y (f x) = 0) :
    (τ.module.lieAction (Z)).eigenspace z = LinearMap.range f := by
  apply VoganCompactType.TopConditions.eigenspace_eq (D := γ.gradingGenerator)
  refine ⟨mt LinearMap.range_eq_bot.mp hn,?_,hf.stable_range h hu,hf.fixed_range h,?_⟩
  · obtain ⟨Y,hy⟩ := h.compactLift (lie_self (Z))
    rintro _ ⟨x,rfl⟩
    change f x ∈ (τ.module.lieAction (Z)).eigenspace z
    rw [Module.End.mem_eigenspace_iff,← hy,hf.lie,hs.scalar Y hy,map_smul,← add_smul,sub_add_cancel]
  · intro k ha hne
    have hc : ⁅Z,Ad k (Z)⁆ = 0 := by rw [← lie_skew,neg_eq_zero]; exact ha.commute
    obtain ⟨Y,hy⟩ := h.compactLift hc
    let X : R.realKAlgebra := ⟨R.maximalCompactAdjoint k γ.gradingGenerator.val,
      R.maximalCompactAdjoint_mem_realKAlgebra k γ.gradingGenerator.property⟩
    apply τ.le_lowerSpectrum X
    · rintro _ ⟨x,rfl⟩
      change τ.module.lieAction (Ad k (Z)) (f x) ∈ _
      rw [← hy,hf.lie]
      exact (LinearMap.range f).add_mem (LinearMap.mem_range_self f _)
        ((LinearMap.range f).smul_mem _ (LinearMap.mem_range_self f _))
    · rintro _ ⟨x,rfl⟩ hx a he
      change τ.module.lieAction (Ad k (Z)) (f x) = _ at he
      rw [← hy,hf.lie] at he
      have he' : μ.module.lieAction Y x = (a - Q.transferTrace Y) • x := by
        apply hf.injective hn
        rw [map_smul,sub_smul,eq_sub_iff_add_eq]; exact he
      have hb := hs.strict k ha hne Y hy x (fun h0 => hx (h0 ▸ map_zero f)) _ he'
      rwa [sub_add_cancel] at hb

omit hs in
theorem separation {μ μ' : VoganCompactType.{u,v,0} Q.levi.group} {τ : VoganCompactType.{u,v,0} R}
    (hg : BottomSpectrum γ Q μ' z) (hm : BottomSpectrum γ Q μ z)
    (hb : Q.HasCompactBottom μ τ) (hb' : Q.HasCompactBottom μ' τ) : μ.IsEquivalent μ' := by
  obtain ⟨f,hf,hn,hu⟩ := hb
  obtain ⟨g,hg',hn',hu'⟩ := hb'
  exact hf.equivalent_of_range_eq hg' hn hn' ((hm.eigenspace_eq h hf hn hu).symm.trans
    (hg.eigenspace_eq h hg' hn' hu'))
end BottomSpectrum
end VoganThetaParabolic
end Langlands.RealReductive
