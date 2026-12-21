import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRestriction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLine

/-! # Jacquet functionals on smooth two-component induction -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component

open Langlands.RealReductive MeasureTheory

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G : Type*} [Group G] [TopologicalSpace G] {R : RealReductiveGroup 𝔸 H}
  {P Q : ParabolicPair R} (c : Component H G) {U : Subgroup H}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  {χ : U →* ℂˣ} (D : Option (σ.Space →L[ℂ] σ.Space))

/-- The character of the image of the connected Whittaker subgroup. -/
def imageCharacter (χ : U →* ℂˣ) : U.map c.inc →* ℂˣ :=
  χ.comp (U.equivMapOfInjective c.inc c.embedding.injective).symm.toMonoidHom

omit [IsTopologicalGroup H] in
@[simp] theorem imageCharacter_apply (u : U) :
    c.imageCharacter χ (U.equivMapOfInjective c.inc c.embedding.injective u) = χ u := by
  simp only [imageCharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]

/-- Restrict to the identity chart before evaluating the connected functional. -/
def pull (Ω : Whittaker.functionals U χ (Ind P σ ν)) :
    Whittaker.functionals (U.map c.inc) (c.imageCharacter χ) (c.induction P σ ν D) := by
  refine ⟨Ω.val.comp (c.res _ D false), ?_⟩
  intro u F
  obtain ⟨m, rfl⟩ := (U.equivMapOfInjective c.inc c.embedding.injective).surjective u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Subgroup.coe_equivMapOfInjective_apply,
    res_induction, imageCharacter_apply]
  exact Ω.property m _

theorem pull_apply (Ω : Whittaker.functionals U χ (Ind P σ ν)) (F : c.induced P σ ν D) :
    (c.pull D Ω).val F = Ω.val (c.res _ D false F) := rfl

section Integral

variable [MeasurableSpace H] {a : JacquetCell U} {ω : Module.Dual ℂ σ.Space}
    {p : ℂ → P.ComplexDual} {Ω : ∀ z, Whittaker.functionals U χ (Ind P σ (p z))} {S A : Set ℂ}

/-- The Haar integral is taken in the same connected unipotent coordinates. -/
theorem pull_integral (h : Continues a χ σ p ω Ω S A) {z : ℂ} (hz : z ∈ A)
    (F : c.induced P σ (p z) D) :
    let K := fun n : a.domain => ω (F.val ((c.inc n.val)⁻¹ * c.inc a.long)) *
      (χ (Subgroup.inclusion a.le n) : ℂ)⁻¹
    Integrable K a.μ ∧ (∫ n, K n ∂a.μ) = (c.pull D (Ω z)).val F := by
  have he (n : a.domain) : (c.res _ D false F).val (n.val⁻¹ * a.long) =
      F.val ((c.inc n.val)⁻¹ * c.inc a.long) := by
    change F.val (c.inc _) = _
    rw [map_mul, map_inv]
  have hi := h.integral z hz (c.res _ D false F)
  have hk : integrand a χ ω (c.res _ D false F) = fun n : a.domain =>
      ω (F.val ((c.inc n.val)⁻¹ * c.inc a.long)) *
        (χ (Subgroup.inclusion a.le n) : ℂ)⁻¹ := by
    funext n
    rw [integrand, he]
  rw [hk] at hi
  exact hi

/-- Constancy of the compact restriction in the first chart alone gives
analytic dependence of this Jacquet evaluation. -/
theorem pull_analytic (h : Continues a χ σ p ω Ω S A)
    (F : ∀ z, c.induced P σ (p z) D)
    (hf : ∀ z k, k ∈ R.maximalCompact → (F z).val (c.inc k) = (F 0).val (c.inc k)) :
    AnalyticOnNhd ℂ (fun z => (c.pull D (Ω z)).val (F z)) S :=
  h.analytic (fun z => c.res _ D false (F z)) hf

end Integral

variable {w : WeylLift P Q}

/-- Descent of the ordinary comparison through restriction. The optional
reflection operators on the two inducing spaces may differ. -/
theorem pull_whittaker (D' : Option ((w.act σ).Space →L[ℂ] (w.act σ).Space))
    {T : w.Operator σ ν} {Ω : Whittaker.functionals U χ (Ind P σ ν)}
    {Ωw : Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter ν))}
    (h : w.WhittakerEquation σ ν T Ω Ωw)
    (N : (c.induction P σ ν D).IntertwiningMap (c.induction Q (w.act σ) (w.parameter ν) D'))
    (hN : ∀ F, c.res _ D' false (N F) = T (c.res _ D false F)) :
    (c.pull D' Ωw).val.comp N.toLinearMap = (c.pull D Ω).val := by
  apply LinearMap.ext
  intro F
  change Ωw.val (c.res _ D' false (N F)) = Ω.val (c.res _ D false F)
  rw [hN]
  exact LinearMap.congr_fun h _

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
