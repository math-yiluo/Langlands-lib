import Langlands.Representation.Archimedean.HighestWeightCyclicIntertwiner
import Langlands.Representation.RealReductive.CompactCartanKRootBasis
import Langlands.Representation.RealReductive.CompactCartanTensorWeights

/-! # Highest weights for the compact Lie algebra -/

noncomputable section

open Langlands.Algebra.HarishChandra Langlands.Archimedean
open scoped TensorProduct

set_option autoImplicit false

universe u v w s

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {W : Type s} [AddCommGroup W] [Module ℂ W]

local notation "L" => R.complexLieAlgebra
local notation "K" => R.kAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱

/-- The compact highest weight space for a representation of the compact
Lie algebra, tested on the complex Cartan and the positive compact roots. -/
def compactCartanKHighestWeightSpace (h𝔱 : R.IsCompactCartan 𝔱) (Δ : Set (𝔱 →ₗ[ℝ] ℂ))
    (d : K →ₗ⁅ℂ⁆ Module.End ℂ V) (ν : 𝔱 →ₗ[ℝ] ℂ) : Submodule ℂ V :=
  (⨅ Y : H, (d (R.complexCartanInKEquiv h𝔱 Y)).eigenspace (R.complexCartanForm ν Y)) ⊓
    ⨅ α ∈ R.compactPositiveRoots Δ, ⨅ Y : {Y : K // (Y : L) ∈ R.rootSpace 𝔱 α},
      (d Y.val).ker

theorem mem_compactCartanKHighestWeightSpace (h𝔱 : R.IsCompactCartan 𝔱)
    {d : K →ₗ⁅ℂ⁆ Module.End ℂ V} {ν : 𝔱 →ₗ[ℝ] ℂ} {x : V} :
    x ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ d ν ↔
      (∀ Y : H, d (R.complexCartanInKEquiv h𝔱 Y) x = R.complexCartanForm ν Y • x) ∧
      ∀ α ∈ R.compactPositiveRoots Δ, ∀ Y : K, (Y : L) ∈ R.rootSpace 𝔱 α → d Y x = 0 := by
  simp only [compactCartanKHighestWeightSpace, Submodule.mem_inf, Submodule.mem_iInf,
    Module.End.mem_eigenspace_iff, LinearMap.mem_ker, Subtype.forall]

/-- Restriction to the compact Lie algebra preserves the compact highest weight space. -/
theorem compactCartanKHighestWeightSpace_restrict (h𝔱 : R.IsCompactCartan 𝔱)
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (ν : 𝔱 →ₗ[ℝ] ℂ) :
    R.compactCartanKHighestWeightSpace h𝔱 Δ (d.comp R.kAlgebra.incl) ν =
      R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) d ν := by
  ext x
  rw [R.mem_compactCartanKHighestWeightSpace h𝔱, R.mem_compactCartanHighestWeightSpace,
    R.mem_compactCartanWeightSpace]
  constructor
  · rintro ⟨hw, hk⟩
    refine ⟨fun X => ?_, fun α hα Y hY => hk α hα ⟨Y, hα.2.2 hY⟩ hY⟩
    have h := hw (R.complexCartanOne X)
    rw [R.complexCartanForm_one] at h
    exact h
  · rintro ⟨hw, hk⟩
    refine ⟨?_, fun α hα Y hY => hk α hα Y hY⟩
    let f := (LinearMap.applyₗ (R := ℂ) x).comp
      (d.toLinearMap.comp (R.complexCartanSubalgebra 𝔱).incl.toLinearMap)
    let g := (LinearMap.toSpanSingleton ℂ V x).comp (R.complexCartanForm ν)
    have hfg : f = g := by
      apply R.complexCartan_ext
      intro X
      change d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) x = R.complexCartanForm ν (R.complexCartanOne X) • x
      rw [R.complexCartanForm_one]
      exact hw X
    exact fun Y => DFunLike.congr_fun hfg Y

/-- Irreducible representations of the compact Lie algebra with the same
highest weight are isomorphic by an intertwiner matching the highest vectors. -/
theorem exists_equiv_of_matching_compactCartanKHighestWeight (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (dV : K →ₗ⁅ℂ⁆ Module.End ℂ V) (dW : K →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hirrV : IsIrreducibleLieRepresentation dV) (hirrW : IsIrreducibleLieRepresentation dW)
    {ν : 𝔱 →ₗ[ℝ] ℂ} {v₀ : V} {w₀ : W} (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hv : v₀ ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ dV ν)
    (hw : w₀ ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ dW ν) :
    ∃ e : V ≃ₗ[ℂ] W, e v₀ = w₀ ∧ ∀ X x, e (dV X x) = dW X (e x) := by
  obtain ⟨X₀, hreg, hsys⟩ := hΔ
  let e := R.complexCartanInKEquiv h𝔱
  let X := -Complex.I • R.complexCartanOne X₀
  obtain ⟨S, α, hα, hroot, hpos, -⟩ := R.exists_sortedWeightBasis_kAlgebra h𝔱 X₀ hreg hsys
  obtain ⟨hvCartan, hvRoot⟩ := (R.mem_compactCartanKHighestWeightSpace h𝔱).mp hv
  obtain ⟨hwCartan, hwRoot⟩ := (R.mem_compactCartanKHighestWeightSpace h𝔱).mp hw
  let b := S.b.reindex Fin.revPerm
  let grade (i : Fin S.n) := realWeight S.w (e X) i.rev
  have hgrade : Monotone grade := fun _ _ hij => S.antitone (Fin.rev_le_rev.mpr hij)
  have hb (i : Fin S.n) : b i = S.b i.rev := by simp [b, Fin.revPerm]
  have hbracket (i : Fin S.n) : ⁅(e X : K), b i⁆ = (grade i : ℂ) • b i := by
    rw [hb, S.lie_eq i.rev (e X)]
    congr 1
    change S.w i.rev (e X) = ((S.w i.rev (e X)).re : ℂ)
    have hν : (α i.rev X₀).re = 0 := by
      by_cases hz : α i.rev = 0
      · simp [hz]
      · exact (compactCartanRootNegation R 𝔱 h𝔱 _ ⟨hz, (Submodule.ne_bot_iff _).mpr
          ⟨(S.b i.rev : L), hroot i.rev, fun h => S.b.ne_zero i.rev (Subtype.ext h)⟩⟩).1 X₀
    rw [hα, show R.complexCartanForm (α i.rev) X = -Complex.I * α i.rev X₀ by
      simp [X, R.complexCartanForm_one, smul_eq_mul]]
    apply Complex.ext
    · simp
    · simp [Complex.mul_im, hν]
  refine exists_intertwiner_of_matching_highest_vectors dV dW hirrV hirrW v₀ w₀ hv₀ hw₀
    (e X : K) (R.complexCartanForm ν X) (hvCartan X) (hwCartan X)
    b grade hgrade hbracket ?_
  intro i hi
  rw [hb]
  rcases hi.eq_or_lt with hz | hp
  · obtain ⟨h, hh⟩ := (S.zero i.rev hz.symm).1
    change ((e h : R.complexCartanInK h𝔱) : K) = S.b i.rev at hh
    rw [← hh]
    exact ⟨R.complexCartanForm ν h, hvCartan h, hwCartan h⟩
  · exact ⟨0, by simpa using hvRoot _ ((hpos i.rev).mp hp) _ (hroot i.rev),
      by simpa using hwRoot _ ((hpos i.rev).mp hp) _ (hroot i.rev)⟩

end Langlands.RealReductive.RealReductiveGroup
