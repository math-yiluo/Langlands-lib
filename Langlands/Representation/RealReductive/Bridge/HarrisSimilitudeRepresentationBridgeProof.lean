import Langlands.Representation.RealReductive.Bridge.HarrisSimilitude
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeHilbertRealization
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeRepresentationProof
import Langlands.Representation.RealReductive.CompactFiniteDifferential

noncomputable section

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

section HilbertDifferentiation

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation G)

local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸

local notation "K" => R.maximalCompact
local notation "W" => (continuousFinite (π.action.comp (K).subtype)).toSubmodule

private theorem hasLieDerivativeFrechet_of_exp {X : R.lieAlgebra} {x y : π.Space}
    (h : HasDerivAt (fun t : ℝ => π.action (R.exp (t • X)) x) y 0) :
    HasLieDerivativeFrechet R π.toFrechet X x y := by
  simpa only [HasLieDerivativeFrechet, HilbertRepresentation.toFrechet,
    zero_add, zero_smul, R.exp_zero, map_one, one_apply_eq_self]
    using! h.tendsto_slope_zero

private theorem compactFiniteLieAction_adjoint
    (hadm : Archimedean.IsAdmissible π.action K) (k : K) (x : W)
    (X : R.lieAlgebra) :
    π.action k ((R.compactFiniteLieAction π hadm ((1 : ℂ) ⊗ₜ[ℝ] X) x : W) : π.Space) =
      (R.compactFiniteLieAction π hadm ((1 : ℂ) ⊗ₜ[ℝ] R.maximalCompactAdjoint k X)
        ((continuousFinite (π.action.comp (K).subtype)).toRepresentation k x) : π.Space) := by
  let g : G := k
  let c : ℝ → G := fun t => g * R.exp (t • X) * g⁻¹
  have hvel := R.hasDerivAt_toUnits_exp_smul X
  have hconj := (hvel.const_mul ((R.toUnits g : 𝔸ˣ) : 𝔸)).mul_const
    ((R.toUnits g)⁻¹ : 𝔸ˣ).val
  have hc : HasDerivAt (fun t => ((R.toUnits (c t) : 𝔸ˣ) : 𝔸))
      (R.maximalCompactAdjoint k X : 𝔸) 0 := by
    simpa only [c, g, map_mul, map_inv, Units.val_mul, R.coe_maximalCompactAdjoint] using hconj
  have h₁ := R.hasDerivAt_compactFiniteLieAction π hadm (fun t => R.exp (t • X)) X
    (by simp) hvel x
  have h₂ := R.hasDerivAt_compactFiniteLieAction π hadm c (R.maximalCompactAdjoint k X)
    (by simp [c]) hc ((continuousFinite (π.action.comp (K).subtype)).toRepresentation k x)
  have hcomp := ((π.action g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h₁
  have heq :
      (fun t : ℝ => π.action g (π.action (R.exp (t • X)) x)) =
        fun t => π.action (c t) (π.action g x) := by
    funext t
    change (π.action g * π.action (R.exp (t • X))) x =
      (π.action (c t) * π.action g) x
    rw [← map_mul, ← map_mul]
    simp only [c, mul_assoc, inv_mul_cancel, mul_one]
  change HasDerivAt (fun t => π.action g (π.action (R.exp (t • X)) x)) _ _ at hcomp
  rw [heq] at hcomp
  exact hcomp.unique h₂

private theorem harishChandraModuleOf_admissibleHilbert
    (hadm : Archimedean.IsAdmissible π.action K) :
    harishChandraSpace R π.toFrechet = W ∧
      ∃ (ρ : Representation ℂ K (harishChandraSpace R π.toFrechet))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)),
        IsHarishChandraModuleOf R π.toFrechet ρ dπ := by
  let ρ := (continuousFinite (π.action.comp (K).subtype)).toRepresentation
  let dπ := R.compactFiniteLieAction π hadm
  have hderiv (X : R.lieAlgebra) (x : W) :
      HasLieDerivativeFrechet R π.toFrechet X x.val (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x).val :=
    hasLieDerivativeFrechet_of_exp R π
      (R.hasDerivAt_compactFiniteLieAction π hadm (fun t => R.exp (t • X)) X
        (by simp) (R.hasDerivAt_toUnits_exp_smul X) x)
  have hspace : harishChandraSpace R π.toFrechet = W := by
    refine le_antisymm inf_le_left ?_
    intro x hx
    refine ⟨hx, (mem_smoothVectorsFrechet_iff R π.toFrechet x).mpr ?_⟩
    have hstable (Xs : List R.lieAlgebra) :
        ∃ y : W, iteratedLieDerivativeFrechet R π.toFrechet Xs x = y.val := by
      induction Xs with
      | nil => exact ⟨⟨x, hx⟩, rfl⟩
      | cons X Xs ih =>
        obtain ⟨y, hy⟩ := ih
        exact ⟨dπ ((1 : ℂ) ⊗ₜ[ℝ] X) y, by
          rw [iteratedLieDerivativeFrechet_cons, hy, (hderiv X y).lieDerivativeFrechet_eq]⟩
    intro Xs
    obtain ⟨y, hy⟩ := hstable Xs
    constructor
    · intro X
      rw [iteratedLieDerivativeFrechet_cons, hy, (hderiv X y).lieDerivativeFrechet_eq]
      exact hderiv X y
    · exact π.continuous_action.comp (continuous_id.prodMk continuous_const)
  have hgk : R.IsGKModule ρ dπ := by
    refine R.harishChandraPair.isGKModule_continuousFinite
      (fun x => π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))
      dπ ?_ ?_
    · intro γ Y hγ x
      change R.IsPairTangent γ Y at hγ
      obtain ⟨h₀, X, rfl, hX⟩ := hγ
      exact R.hasDerivAt_compactFiniteLieAction π hadm (fun t => (γ t : G)) X
        (congrArg Subtype.val h₀) hX x
    · intro k Y x
      induction Y using TensorProduct.inductionOn with
      | tmul z X =>
        rw [TensorProduct.tmul_eq_smul_one_tmul]
        simpa only [map_smul, LinearMap.smul_apply, Submodule.coe_smul,
          R.harishChandraPair_ad, R.pairAdjoint_tmul, MonoidHom.comp_apply, Subgroup.subtype_apply,
          dπ] using
          congrArg (fun y : π.Space => z • y) (compactFiniteLieAction_adjoint R π hadm k x X)
      | add Y Z hY hZ =>
        simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hY, hZ]
  have h : ∃ (ρ : Representation ℂ K W) (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W),
      (∀ (k : K) (x : W), (ρ k x : π.Space) = π.action k x) ∧
      (∀ (X : R.lieAlgebra) (x : W), (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x : π.Space) =
        lieDerivativeFrechet R π.toFrechet X x.val) ∧ R.IsGKModule ρ dπ :=
    ⟨ρ, dπ, fun _ _ => rfl, fun X x => (hderiv X x).lieDerivativeFrechet_eq.symm, hgk⟩
  refine ⟨hspace, ?_⟩
  rwa [← hspace] at h

end HilbertDifferentiation

universe u v w h h'

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "R" => harrisSimilitude D C

/-- Admissibility, Hilbert realization and differentiation for the Harris bridge. -/
theorem harrisSimilitudeRepresentationBridge :
    HarrisSimilitudeRepresentationBridge.{u,v,w,h,h'} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  refine ⟨isAdmissible_harrisSimilitude_of_splitCharacter D C,
    exists_harrisRepresentation_of_separableHilbert D C, ?_⟩
  intro P
  rintro ⟨ψ, hψ⟩
  let π := harrisHilbertRepresentation D C P
  have hadm : Archimedean.IsAdmissible π.action (RealReductiveGroup.maximalCompact R) :=
    isAdmissible_harrisSimilitude_of_harrisStabilizer D C π hψ P.admissible
  obtain ⟨hspace, ρ, dπ, hModule⟩ := harishChandraModuleOf_admissibleHilbert R π hadm
  refine ⟨fun x => ?_, ρ, dπ, hModule, ?_⟩
  · rw [hspace]
    exact SetLike.ext_iff.mp (finitePart_harrisSimilitude_eq D C P.linearAction hψ) x
  · intro z x hx
    have hreal (X : D.realLieAlgebra) :
        (dπ (harrisSimilitudeComplexLieEquiv D C ((1 : ℂ) ⊗ₜ[ℝ] X)) x).val =
          (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) ⟨x.1, hx⟩ : P.Space) := by
      rw [harrisSimilitudeComplexLieEquiv_tmul, hModule.2.1]
      apply HasLieDerivativeFrechet.lieDerivativeFrechet_eq
      apply hasLieDerivativeFrechet_of_exp R π
      have hcurve :
          (fun t : ℝ => π.action
            (RealReductiveGroup.exp R (t • harrisSimilitudeRealLieEquiv D C X)) x.val) =
          fun t => P.action (D.pointsExp C (t • X)) x.val := by
        funext t
        rw [← map_smul, harrisSimilitude_exp_eq_pointsExp]
        rfl
      rw [hcurve]
      exact P.differentiates X ⟨x.1, hx⟩
    induction z using TensorProduct.inductionOn with
    | tmul z X =>
      rw [TensorProduct.tmul_eq_smul_one_tmul]
      simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul, hreal]
      rfl
    | add z z' hz hz' =>
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hz, hz']
      rfl

end Langlands.RealReductive.Bridge
