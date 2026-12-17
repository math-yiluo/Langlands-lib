import Langlands.Endoscopy.Principal.GeometricRepresentative
import Langlands.Endoscopy.Principal.TorusDiagram
import Mathlib.Analysis.Complex.Basic

/-! # Dependence of the absolute Artin factor on the principal L-embedding -/

open SemidirectProduct

namespace Langlands.Endoscopy.Principal

noncomputable section

attribute [local instance] Langlands.Group.Center.centerCommGroup

/-- The four unchanged factors, with the Artin ε-factor of the fixed
Whittaker normalization. -/
structure FixedFactors where
  ε : ℂˣ
  Inew : ℂˣ
  II : ℂˣ
  IV : ℂˣ

/-- Corrected Whittaker normalization, Kottwitz–Shelstad (5.5.2). -/
def FixedFactors.artin (F : FixedFactors) (III : ℂˣ) : ℂˣ :=
  F.ε * (F.Inew * III)⁻¹ * F.II * F.IV

/-- Scalar conversion from the change of the third factor. -/
theorem FixedFactors.artin_change (F : FixedFactors) (c x y : ℂˣ) (h : y = c⁻¹ * x) :
    (F.artin y : ℂ) = (c : ℂ) * (F.artin x : ℂ) := by
  have he : F.artin y = c * F.artin x := by
    simp only [artin, h, mul_inv_rev, inv_inv]
    ac_rfl
  rw [he, Units.val_mul]

/-- Extend values on matching data to the nonmatching case. -/
def factorOrZero {X : Type*} (f : X → ℂˣ) : Option X → ℂ
  | none => 0
  | some x => f x

universe u v w a b t

section

variable {Γ : Type u} {G D H : Type v} [Group Γ] [Group G] [CommGroup D] [Group H]
  [TopologicalSpace Γ] {q : G →* D} {θ : MulAut G} {θD : MulAut D}
  {W : Type a} {Hdual Gdual : Type b} [Group W] [Group Hdual] [Group Gdual]
  [TopologicalSpace W] [TopologicalSpace Hdual] [TopologicalSpace Gdual]
  {h : W →* MulAut Hdual} {g : W →* MulAut Gdual}

/-- Torus normalization alone, for every continuous central cocycle and
rational quotient point. `deligne` gives Deligne-normalized characters. -/
def CorrectedTorusPairing (Q : GeometricQuotient.{u,v,w} Γ q θ θD)
    (P₀ : TorusComplex.Pairing (TorusComplex.points Q.actD)
      (TorusComplex.parameters (centerAction g)))
    (deligne : (W → Subgroup.center Gdual) → D →* ℂˣ) : Prop :=
  ∀ α, (TorusComplex.parameters (centerAction g)).IsCycle (α, 1) →
    ∀ d, P₀.pair (1, Q.baseD d) (α, 1) = (deligne α d)⁻¹

/-- The character in the classical Artin convention. Its invariance
is a condition on the character, allowing the parameter to move. -/
def IsArtinCharacter [TopologicalSpace D] (θD : MulAut D)
    (deligne : (W → Subgroup.center Gdual) → D →* ℂˣ)
    (α : W → Subgroup.center Gdual) (χD : D →* ℂˣ) : Prop :=
  Continuous χD ∧ (∀ d, χD (θD d) = χD d) ∧ ∀ d, χD d = (deligne α d)⁻¹

/-- Inverting a central parameter preserves the continuous cocycle condition. -/
theorem inv_parameter_cycle [IsTopologicalGroup Gdual] {α : W → Subgroup.center Gdual}
    (ha : (TorusComplex.parameters (centerAction g)).IsCycle (α, 1)) :
    (TorusComplex.parameters (centerAction g)).IsCycle (α⁻¹, 1) := by
  refine ⟨(show Continuous α from ha.1).inv, fun σ τ => ?_, fun _ => Subsingleton.elim _ _⟩
  change (α (σ * τ))⁻¹ = (α σ)⁻¹ * centerAction g σ (α τ)⁻¹
  have e : α (σ * τ) = α σ * centerAction g σ (α τ) := ha.2.1 σ τ
  rw [e, map_inv, mul_inv_rev, mul_comm]

/-- In the projected pairing the inverse cocycle evaluates to the inverse
Artin character, by multiplicativity on cycles. -/
theorem CorrectedTorusPairing.inverse_value [IsTopologicalGroup Gdual] [TopologicalSpace D]
    {Q : GeometricQuotient.{u,v,w} Γ q θ θD}
    {P₀ : TorusComplex.Pairing (TorusComplex.points Q.actD)
      (TorusComplex.parameters (centerAction g))}
    {deligne : (W → Subgroup.center Gdual) → D →* ℂˣ}
    {α : W → Subgroup.center Gdual} {χD : D →* ℂˣ}
    (hn : CorrectedTorusPairing Q P₀ deligne)
    (ha : (TorusComplex.parameters (centerAction g)).IsCycle (α, 1))
    (hc : IsArtinCharacter θD deligne α χD) (d : D) :
    P₀.pair (1, Q.baseD d) (α⁻¹, 1) = (χD d)⁻¹ := by
  have hx : (TorusComplex.points Q.actD).IsCycle (1, Q.baseD d) := by
    refine ⟨IsLocallyConstant.const _, fun _ _ => Subsingleton.elim _ _, fun σ => ?_⟩
    change (1 : Q.Dbar) = (Q.baseD d)⁻¹ * Q.actD σ (Q.baseD d)
    rw [Q.fixedD, inv_mul_cancel]
  have h1 : (TorusComplex.parameters (centerAction g)).IsCycle 1 := by
    refine ⟨continuous_const, fun σ τ => ?_, fun _ => Subsingleton.elim _ _⟩
    change (1 : Subgroup.center Gdual) = 1 * centerAction g σ 1
    rw [map_one, mul_one]
  have hunit : P₀.pair (1, Q.baseD d) 1 = 1 := by
    apply mul_right_cancel (b := P₀.pair (1, Q.baseD d) (α, 1))
    rw [← P₀.mul_right _ _ _ hx h1 ha (by rwa [one_mul]), one_mul, one_mul]
  have hprod : (α⁻¹, (1 : PUnit)) * (α, 1) = 1 := Prod.ext (inv_mul_cancel _) (one_mul _)
  apply eq_inv_of_mul_eq_one_left
  rw [hc.2.2, ← hn α ha, ← P₀.mul_right _ _ _ hx (inv_parameter_cycle ha) ha
    (by rwa [hprod]), hprod, hunit]

/-- The two evaluations for a single related regular pair. The tori, the
horizontal L-embeddings from the common χ-data, the pairing and the
remaining factors are shared. Adjointness is imposed on all cycles. -/
structure RelatedFactors (Q : GeometricQuotient.{u,v,w} Γ q θ θD)
    (γ : H) (δ : G) (θdual : MulAut Gdual)
    (ξ ξ' : (Hdual ⋊[h] W) →ₜ* (Gdual ⋊[g] W))
    (P₀ : TorusComplex.Pairing (TorusComplex.points Q.actD)
      (TorusComplex.parameters (centerAction g))) where
  R : RelatedTori Q γ δ
  B : TorusDiagram.{a,b,b,t} h g θdual
  η : W → B.T
  η' : W → B.T
  initial : B.IsEta ξ η
  square : B.Square ξ' η'
  P : TorusComplex.Pairing R.complex B.complex
  natural : TorusComplex.Natural R.project B.includeCenter P P₀
  fixed : FixedFactors

namespace RelatedFactors

variable {Q : GeometricQuotient.{u,v,w} Γ q θ θD} {γ : H} {δ : G} {θdual : MulAut Gdual}
  {ξ ξ' : (Hdual ⋊[h] W) →ₜ* (Gdual ⋊[g] W)}
  {P₀ : TorusComplex.Pairing (TorusComplex.points Q.actD)
    (TorusComplex.parameters (centerAction g))}
  (X : RelatedFactors.{u,v,w,a,b,t} Q γ δ θdual ξ ξ' P₀)

/-- ΔIII evaluated on the geometric representative and the inverse Weil cocycle. -/
def third (η : W → X.B.T) : ℂˣ :=
  X.P.pair X.R.representative (X.B.representative η)

/-- Absolute Artin factor for the first embedding. -/
def first : ℂˣ := X.fixed.artin (X.third X.η)

/-- Absolute Artin factor for the second embedding. -/
def second : ℂˣ := X.fixed.artin (X.third X.η')

end RelatedFactors
end

/-- Geometric comparison of principal absolute factors in AGIKMS E.5.
`some X` uses the common presentation of a matching pair and `none` gives
zero on both sides. The multiplier on the twisted space is in coordinates
`δ ⋊ θ`. -/
def GeometricVariationStatement : Prop :=
  ∀ {Γ : Type u} {G D H : Type v} [Group Γ] [Group G] [CommGroup D] [Group H]
    [TopologicalSpace Γ] [TopologicalSpace G] [TopologicalSpace D]
    {q : G →* D} {θ : MulAut G} {θD : MulAut D}
    (Q : GeometricQuotient.{u,v,w} Γ q θ θD)
    {W : Type a} {Hdual Gdual : Type b} [Group W] [Group Hdual] [Group Gdual]
    [TopologicalSpace W] [TopologicalSpace Hdual] [TopologicalSpace Gdual] [IsTopologicalGroup Gdual]
    {h : W →* MulAut Hdual} {g : W →* MulAut Gdual} {θdual : MulAut Gdual}
    {ξ ξ' : (Hdual ⋊[h] W) →ₜ* (Gdual ⋊[g] W)}
    {α : W → Subgroup.center Gdual}
    (P₀ : TorusComplex.Pairing (TorusComplex.points Q.actD)
      (TorusComplex.parameters (centerAction g)))
    (deligne : (W → Subgroup.center Gdual) → D →* ℂˣ) (χD : D →* ℂˣ)
    (γ : H) (δ : G),
    Continuous q → IsRatio θdual ξ ξ' α → CorrectedTorusPairing Q P₀ deligne →
    IsArtinCharacter θD deligne α χD →
    let E := RelatedFactors.{u,v,w,a,b,t} Q γ δ θdual ξ ξ' P₀
    Continuous (χD.comp q) ∧ (∀ x, χD.comp q (θ x) = χD.comp q x) ∧
    (∀ X : E, X.B.IsEta ξ' X.η' ∧ X.η' = (fun σ => X.B.center (α σ) * X.η σ) ∧
      X.third X.η' = (χD (q δ))⁻¹ * X.third X.η) ∧
    ∀ m : Option E, factorOrZero RelatedFactors.second m =
      (χD (q δ) : ℂ) * factorOrZero RelatedFactors.first m

end
end Langlands.Endoscopy.Principal
