import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic
import Langlands.Representation.RealReductive.SphericalFunction

/-!
# The real Harish-Chandra Schwartz space

`schwartzSpace` is the membership predicate for smooth complex functions on
`⁰G` whose mixed invariant derivatives have finite Harish-Chandra seminorms.
The Lie algebra and exponential of `⁰G` come from its closed linear
realization. Lists of real Lie-algebra directions give the monomials in the
two actions of the complex universal enveloping algebra.
-/

noncomputable section

open Langlands.LinearLieGroup
open scoped ContDiff ENNReal Manifold

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

private def zeroToUnits : R.zeroGroup →* 𝔸ˣ :=
  R.toUnits.comp R.zeroGroup.subtype

private theorem isClosedEmbedding_zeroToUnits : Topology.IsClosedEmbedding R.zeroToUnits :=
  R.isClosedEmbedding.comp R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal

private theorem isClosed_zeroToUnits_range : IsClosed (R.zeroToUnits.range : Set 𝔸ˣ) := by
  rw [MonoidHom.coe_range]
  exact R.isClosedEmbedding_zeroToUnits.isClosed_range

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- The real Lie algebra of `⁰G`, in the given ambient algebra. -/
def zeroGroupLieAlgebra : Submodule ℝ 𝔸 :=
  lieSubmodule R.zeroToUnits.range R.isClosed_zeroToUnits_range

private theorem zeroExpStructure :
    IsExpLieAlgebra R.zeroToUnits.range R.zeroGroupLieAlgebra :=
  isExpLieAlgebra_of_isClosed _ R.isClosed_zeroToUnits_range

private def zeroRangeEquiv : R.zeroGroup ≃ₜ* R.zeroToUnits.range :=
  rangeHomeomorph R.isClosedEmbedding_zeroToUnits

/-- The intrinsic exponential of the closed subgroup `⁰G`. -/
def zeroGroupExp (X : R.zeroGroupLieAlgebra) : R.zeroGroup :=
  R.zeroRangeEquiv.symm (R.zeroExpStructure.expG X)

/-- Smoothness on `⁰G`, expressed in the exponential chart at each point. -/
def IsSmoothOnZeroGroup (f : R.zeroGroup → ℂ) : Prop :=
  ∀ g : R.zeroGroup,
    ContDiffAt ℝ ∞ (fun X : R.zeroGroupLieAlgebra => f (g * R.zeroGroupExp X)) 0

/-- Differentiation along the left-invariant vector field with value `X` at the identity. -/
def leftInvariantDerivative (X : R.zeroGroupLieAlgebra) (f : R.zeroGroup → ℂ)
    (g : R.zeroGroup) : ℂ :=
  deriv (fun t : ℝ => f (g * R.zeroGroupExp (t • X))) 0

/-- Differentiation along the right-invariant vector field with value `X` at the identity. -/
def rightInvariantDerivative (X : R.zeroGroupLieAlgebra) (f : R.zeroGroup → ℂ)
    (g : R.zeroGroup) : ℂ :=
  deriv (fun t : ℝ => f (R.zeroGroupExp (t • X) * g)) 0

/-- The composition of left and right invariant derivatives specified by two words.
The empty word acts as the identity. -/
def mixedInvariantDerivative (left right : List R.zeroGroupLieAlgebra) (f : R.zeroGroup → ℂ) :
    R.zeroGroup → ℂ :=
  left.foldr R.leftInvariantDerivative (right.foldr R.rightInvariantDerivative f)

private def smoothFunctionSubmodule : Submodule ℂ (R.zeroGroup → ℂ) where
  carrier := {f | R.IsSmoothOnZeroGroup f}
  zero_mem' := fun _ => contDiffAt_const
  add_mem' hf hh g := (hf g).add (hh g)
  smul_mem' c _ hf g := (hf g).const_smul c

private theorem contMDiff_comp_zeroRangeEquiv_symm {f : R.zeroGroup → ℂ}
    (hf : R.IsSmoothOnZeroGroup f) :
    letI := R.zeroExpStructure.chartedSpace
    ContMDiff 𝓘(ℝ, R.zeroGroupLieAlgebra) 𝓘(ℝ, ℂ) ∞ (f ∘ R.zeroRangeEquiv.symm) := by
  let := R.zeroExpStructure.chartedSpace
  intro g
  apply R.zeroExpStructure.contMDiffAt_iff_expG.mpr
  simpa only [Function.comp_apply, map_mul, zeroGroupExp] using hf (R.zeroRangeEquiv.symm g)

private theorem contDiff_curveInExpCoordinates
    {φ : R.zeroToUnits.range × ℝ → R.zeroToUnits.range}
    (hφ : letI := R.zeroExpStructure.chartedSpace
      ContMDiff (𝓘(ℝ, R.zeroGroupLieAlgebra).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, R.zeroGroupLieAlgebra) ∞ φ)
    {f : R.zeroGroup → ℂ} (hf : R.IsSmoothOnZeroGroup f) (g : R.zeroGroup) :
    ContDiff ℝ ∞ (fun p : R.zeroGroupLieAlgebra × ℝ =>
      f (R.zeroRangeEquiv.symm (φ (R.zeroRangeEquiv g * R.zeroExpStructure.expG p.1, p.2)))) := by
  let := R.zeroExpStructure.chartedSpace
  let := R.zeroExpStructure.lieGroup ∞
  have hfirst : ContMDiff 𝓘(ℝ, R.zeroGroupLieAlgebra × ℝ) 𝓘(ℝ, R.zeroGroupLieAlgebra) ∞
      (fun p : R.zeroGroupLieAlgebra × ℝ => R.zeroRangeEquiv g * R.zeroExpStructure.expG p.1) :=
    contMDiff_const.mul (R.zeroExpStructure.contMDiff_expG.comp contDiff_fst.contMDiff)
  have hsecond : ContMDiff 𝓘(ℝ, R.zeroGroupLieAlgebra × ℝ) 𝓘(ℝ, ℝ) ∞ Prod.snd :=
    contDiff_snd.contMDiff
  exact ((R.contMDiff_comp_zeroRangeEquiv_symm hf).comp (hφ.comp (hfirst.prodMk hsecond))).contDiff

private theorem differentiableAt_alongCurve
    {φ : R.zeroToUnits.range × ℝ → R.zeroToUnits.range}
    (hφ : letI := R.zeroExpStructure.chartedSpace
      ContMDiff (𝓘(ℝ, R.zeroGroupLieAlgebra).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, R.zeroGroupLieAlgebra) ∞ φ)
    {f : R.zeroGroup → ℂ} (hf : R.IsSmoothOnZeroGroup f) (g : R.zeroGroup) :
    DifferentiableAt ℝ (fun t : ℝ => f (R.zeroRangeEquiv.symm (φ (R.zeroRangeEquiv g, t)))) 0 := by
  have h := (R.contDiff_curveInExpCoordinates hφ hf g).comp
    (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ ∞ (fun t : ℝ => ((0 : R.zeroGroupLieAlgebra), t)))
  simpa only [Function.comp_def, IsExpLieAlgebra.expG_zero, mul_one] using
    h.contDiffAt.differentiableAt (x := (0 : ℝ)) (by simp)

/-- Differentiation at time zero of a smooth family of curves, acting on smooth functions. -/
private def curveDerivative (φ : R.zeroToUnits.range × ℝ → R.zeroToUnits.range)
    (hφ : letI := R.zeroExpStructure.chartedSpace
      ContMDiff (𝓘(ℝ, R.zeroGroupLieAlgebra).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, R.zeroGroupLieAlgebra) ∞ φ) :
    R.smoothFunctionSubmodule →ₗ[ℂ] R.smoothFunctionSubmodule where
  toFun f :=
    ⟨fun g => deriv (fun t : ℝ => f.val (R.zeroRangeEquiv.symm (φ (R.zeroRangeEquiv g, t)))) 0, by
      intro g
      let F (Y : R.zeroGroupLieAlgebra) (t : ℝ) :=
        f.val (R.zeroRangeEquiv.symm (φ (R.zeroRangeEquiv g * R.zeroExpStructure.expG Y, t)))
      have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
        R.contDiff_curveInExpCoordinates hφ f.2 g
      have hDeriv := hF.fderiv_apply
        (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := (1 : ℝ))) (m := ∞) (n := ∞) (by simp)
      simpa only [fderiv_apply_one_eq_deriv, F, map_mul, zeroGroupExp,
        ContinuousMulEquiv.apply_symm_apply] using
        hDeriv.contDiffAt (x := (0 : R.zeroGroupLieAlgebra))⟩
  map_add' f h := by
    ext g
    exact deriv_add (R.differentiableAt_alongCurve hφ f.2 g)
      (R.differentiableAt_alongCurve hφ h.2 g)
  map_smul' c f := by
    ext g
    exact deriv_const_smul c (R.differentiableAt_alongCurve hφ f.2 g)

private theorem contMDiff_expCurve (X : R.zeroGroupLieAlgebra) :
    letI := R.zeroExpStructure.chartedSpace
    ContMDiff (𝓘(ℝ, R.zeroGroupLieAlgebra).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, R.zeroGroupLieAlgebra) ∞
      (fun p : R.zeroToUnits.range × ℝ => R.zeroExpStructure.expG (p.2 • X)) := by
  let := R.zeroExpStructure.chartedSpace
  exact (R.zeroExpStructure.contMDiff_expG_comp (contDiff_id.smul contDiff_const)).comp contMDiff_snd

private def leftInvariantOperator (X : R.zeroGroupLieAlgebra) :
    R.smoothFunctionSubmodule →ₗ[ℂ] R.smoothFunctionSubmodule :=
  R.curveDerivative (fun p => p.1 * R.zeroExpStructure.expG (p.2 • X)) (by
    let := R.zeroExpStructure.chartedSpace
    let := R.zeroExpStructure.lieGroup ∞
    exact contMDiff_fst.mul (R.contMDiff_expCurve X))

private def rightInvariantOperator (X : R.zeroGroupLieAlgebra) :
    R.smoothFunctionSubmodule →ₗ[ℂ] R.smoothFunctionSubmodule :=
  R.curveDerivative (fun p => R.zeroExpStructure.expG (p.2 • X) * p.1) (by
    let := R.zeroExpStructure.chartedSpace
    let := R.zeroExpStructure.lieGroup ∞
    exact (R.contMDiff_expCurve X).mul contMDiff_fst)

private theorem coe_leftInvariantOperator (X : R.zeroGroupLieAlgebra)
    (f : R.smoothFunctionSubmodule) :
    (R.leftInvariantOperator X f : R.zeroGroup → ℂ) = R.leftInvariantDerivative X f := by
  funext g
  simp [leftInvariantOperator, curveDerivative, leftInvariantDerivative, zeroGroupExp]

private theorem coe_rightInvariantOperator (X : R.zeroGroupLieAlgebra)
    (f : R.smoothFunctionSubmodule) :
    (R.rightInvariantOperator X f : R.zeroGroup → ℂ) = R.rightInvariantDerivative X f := by
  funext g
  simp [rightInvariantOperator, curveDerivative, rightInvariantDerivative, zeroGroupExp]

private def mixedInvariantOperator (left right : List R.zeroGroupLieAlgebra) :
    R.smoothFunctionSubmodule →ₗ[ℂ] R.smoothFunctionSubmodule :=
  left.foldr (fun X D => (R.leftInvariantOperator X).comp D)
    (right.foldr (fun X D => (R.rightInvariantOperator X).comp D) LinearMap.id)

private theorem coe_mixedInvariantOperator (left right : List R.zeroGroupLieAlgebra)
    (f : R.smoothFunctionSubmodule) :
    (R.mixedInvariantOperator left right f : R.zeroGroup → ℂ) =
      R.mixedInvariantDerivative left right f := by
  induction left with
  | nil =>
    induction right with
    | nil => rfl
    | cons X right ih =>
      simpa only [mixedInvariantOperator, mixedInvariantDerivative, List.foldr_nil, List.foldr_cons,
        LinearMap.comp_apply, coe_rightInvariantOperator] using congrArg (R.rightInvariantDerivative X) ih
  | cons X left ih =>
    simpa only [mixedInvariantOperator, mixedInvariantDerivative, List.foldr_cons,
      LinearMap.comp_apply, coe_leftInvariantOperator] using congrArg (R.leftInvariantDerivative X) ih

variable {R}

/-- The weighted supremum of a mixed invariant derivative, with value `∞`
when the weighted derivative is unbounded. -/
def schwartzDerivativeSeminorm (d : R.IwasawaCoordinates) (left right : List R.zeroGroupLieAlgebra)
    (r : ℝ) (f : R.zeroGroup → ℂ) : ℝ≥0∞ :=
  HarishChandraSchwartz.nu
    (fun g : R.zeroGroup => sphericalXi d (g : G))
    (fun g : R.zeroGroup => R.cartanLength (g : G))
    r (R.mixedInvariantDerivative left right f)

/-- Membership in the Harish-Chandra Schwartz space of `⁰G` (Knapp 1986,
§XII.4, printed p. 450). All mixed weighted seminorms must be finite. -/
def schwartzSpace (d : R.IwasawaCoordinates) (f : R.zeroGroup → ℂ) : Prop :=
  R.IsSmoothOnZeroGroup f ∧
    ∀ (left right : List R.zeroGroupLieAlgebra) (r : ℝ), 0 ≤ r →
      schwartzDerivativeSeminorm d left right r f < ⊤

private theorem schwartzDerivativeSeminorm_zero (d : R.IwasawaCoordinates)
    (left right : List R.zeroGroupLieAlgebra) (r : ℝ) :
    schwartzDerivativeSeminorm d left right r 0 = 0 := by
  have hzero : R.mixedInvariantDerivative left right 0 = 0 := by
    simpa only [coe_mixedInvariantOperator, Submodule.coe_zero] using
      congrArg Subtype.val ((R.mixedInvariantOperator left right).map_zero)
  rw [schwartzDerivativeSeminorm, hzero, HarishChandraSchwartz.nu_zero]

private theorem schwartzDerivativeSeminorm_add_le (d : R.IwasawaCoordinates)
    (left right : List R.zeroGroupLieAlgebra) (r : ℝ)
    {f₁ f₂ : R.zeroGroup → ℂ} (h₁ : R.IsSmoothOnZeroGroup f₁) (h₂ : R.IsSmoothOnZeroGroup f₂) :
    schwartzDerivativeSeminorm d left right r (f₁ + f₂) ≤
      schwartzDerivativeSeminorm d left right r f₁ + schwartzDerivativeSeminorm d left right r f₂ := by
  have hadd : R.mixedInvariantDerivative left right (f₁ + f₂) =
      R.mixedInvariantDerivative left right f₁ + R.mixedInvariantDerivative left right f₂ := by
    simpa only [coe_mixedInvariantOperator, Submodule.coe_add] using
      congrArg Subtype.val ((R.mixedInvariantOperator left right).map_add ⟨f₁, h₁⟩ ⟨f₂, h₂⟩)
  simp only [schwartzDerivativeSeminorm, hadd]
  exact HarishChandraSchwartz.nu_add_le _ _

private theorem schwartzDerivativeSeminorm_smul (d : R.IwasawaCoordinates)
    (left right : List R.zeroGroupLieAlgebra) (r : ℝ) (c : ℂ)
    {f : R.zeroGroup → ℂ} (hf : R.IsSmoothOnZeroGroup f) :
    schwartzDerivativeSeminorm d left right r (c • f) =
      ‖c‖ₑ * schwartzDerivativeSeminorm d left right r f := by
  have hsmul : R.mixedInvariantDerivative left right (c • f) =
      c • R.mixedInvariantDerivative left right f := by
    simpa only [coe_mixedInvariantOperator, Submodule.coe_smul] using
      congrArg Subtype.val ((R.mixedInvariantOperator left right).map_smul c ⟨f, hf⟩)
  simp only [schwartzDerivativeSeminorm, hsmul, HarishChandraSchwartz.nu_smul]

/-- The complex vector space of Harish-Chandra Schwartz functions on `⁰G`. -/
def schwartzSubmodule (d : R.IwasawaCoordinates) : Submodule ℂ (R.zeroGroup → ℂ) where
  carrier := {f | schwartzSpace d f}
  zero_mem' := ⟨fun _ => contDiffAt_const, fun left right r _ => by
    rw [schwartzDerivativeSeminorm_zero]
    exact ENNReal.zero_lt_top⟩
  add_mem' h₁ h₂ := ⟨fun g => (h₁.1 g).add (h₂.1 g), fun left right r hr =>
    (schwartzDerivativeSeminorm_add_le d left right r h₁.1 h₂.1).trans_lt
      (ENNReal.add_lt_top.mpr ⟨h₁.2 left right r hr, h₂.2 left right r hr⟩)⟩
  smul_mem' c _ hf := ⟨fun g => (hf.1 g).const_smul c, fun left right r hr => by
    rw [schwartzDerivativeSeminorm_smul d left right r c hf.1]
    exact ENNReal.mul_lt_top enorm_lt_top (hf.2 left right r hr)⟩

theorem mem_schwartzSubmodule_iff {d : R.IwasawaCoordinates} {f : R.zeroGroup → ℂ} :
    f ∈ schwartzSubmodule d ↔ schwartzSpace d f :=
  Iff.rfl

/-- The defining real-valued seminorms, indexed by derivative words and a nonnegative exponent. -/
def schwartzSeminormFamily (d : R.IwasawaCoordinates) :
    SeminormFamily ℂ (schwartzSubmodule d)
      (List R.zeroGroupLieAlgebra × List R.zeroGroupLieAlgebra × {r : ℝ // 0 ≤ r}) :=
  fun ⟨left, right, r⟩ =>
    Seminorm.of (fun f => (schwartzDerivativeSeminorm d left right r f).toReal)
      (fun f₁ f₂ => by
        have h₁ := (mem_schwartzSubmodule_iff.mp f₁.2).2 left right r r.2
        have h₂ := (mem_schwartzSubmodule_iff.mp f₂.2).2 left right r r.2
        rw [← ENNReal.toReal_add h₁.ne h₂.ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁.ne, h₂.ne⟩)
          (schwartzDerivativeSeminorm_add_le d left right r
            (mem_schwartzSubmodule_iff.mp f₁.2).1 (mem_schwartzSubmodule_iff.mp f₂.2).1))
      (fun c f => by
        rw [Submodule.coe_smul,
          schwartzDerivativeSeminorm_smul d left right r c (mem_schwartzSubmodule_iff.mp f.2).1,
          ENNReal.toReal_mul, toReal_enorm])

/-- The Harish-Chandra Schwartz topology on `schwartzSubmodule d`. -/
@[instance_reducible]
def schwartzTopology (d : R.IwasawaCoordinates) : TopologicalSpace (schwartzSubmodule d) :=
  (schwartzSeminormFamily d).moduleFilterBasis.topology

theorem schwartzWithSeminorms (d : R.IwasawaCoordinates) :
    letI := schwartzTopology d
    WithSeminorms (schwartzSeminormFamily d) := by
  let := schwartzTopology d
  exact ⟨rfl⟩

end Langlands.RealReductive.RealReductiveGroup
