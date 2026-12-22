import Langlands.Stabilization.Geometric.OrbitalSupport

/-! # The weighted sum at a fixed proper Levi in (10.9) -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

namespace OrbitalLevis

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    (L : OrbitalLevis A) (W : A.D.Γ → ℂ)

/-- Support requirement on a single test. The weighted values on the extended
orbital domain meet any locally finite set of parts in finitely many parts. -/
def WeightedSupport : Prop :=
  ∀ P, A.T.LocallyFinite P →
    {p ∈ P | ∃ i : A.D.gamma p, (⟨p, i⟩ : A.D.Γ) ∈ L.ΓE ∧ W ⟨p, i⟩ ≠ 0}.Finite

/-- Formula (6.4) with the weighted values extended by zero off the domain. -/
def transferred (δ : A.D.ΔE) : ℂ :=
  Finsupp.linearCombination ℂ (L.ΓE.indicator W) (A.D.transfer δ)

/-- The summand of (10.9) on a proper datum, with zero for an irrelevant pair. -/
def properWeighted (x : A.C.proper.Pair) : ℂ :=
  let E := A.C.proper.aux x.1
  (E.weight : ℂ) * A.C.lower orbital x *
    match E.image x.2 with
    | none => 0
    | some δ => L.transferred W δ

/-- The contribution of the distinguished datum in (10.9). -/
def identityWeighted (h : A.G.toMultipleGroup.IsQuasiSplit) : ℂ :=
  ∑ᶠ δ ∈ L.Δ, A.C.b h δ * L.transferred W δ

/-- The extended orbital sum at this Levi in (10.3), before the Weyl factor. -/
def endoscopicWeighted : ℂ := ∑ᶠ γ ∈ L.ΓE, A.C.aEnd γ * W γ

end OrbitalLevis

/-- Weighted conversion at one Levi. Only part (b) of the smaller group's
orbital comparison is used. The final assertion specializes (7.2). -/
def LeviWeightedTermsStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    (L : OrbitalLevis A) (W : A.D.Γ → ℂ),
    (∀ δ, L.transferred W δ =
      ∑ γ ∈ (A.D.transfer δ).support, A.D.transfer δ γ * L.ΓE.indicator W γ) ∧
    ((∃ X, A.T.Bounded X ∧ ∀ γ ∈ L.ΓE, W γ ≠ 0 → ¬ Disjoint X (A.ζ.locus A.V γ.1)) →
      L.WeightedSupport W) ∧
    (A.C.FormSupport orbital → L.WeightedSupport W →
      A.C.Covers orbital L.ΓE L.ΔE →
      (∀ h, ∀ δ ∈ L.ΔE, δ ∉ L.Δ → A.C.b h δ = 0) →
      (Function.support (L.properWeighted W)).Finite ∧
      (∀ h, (Function.support fun δ => A.C.b h δ * L.transferred W δ).Finite) ∧
      (Function.support fun γ => A.C.aEnd γ * W γ).Finite ∧
      (∑ᶠ x, L.properWeighted W x) +
        (if h : A.G.toMultipleGroup.IsQuasiSplit then L.identityWeighted W h else 0) =
          L.endoscopicWeighted W ∧
      (A.G.toMultipleGroup.IsQuasiSplit → (∀ γ, A.C.a γ ≠ 0 → γ ∈ L.Γ) →
        L.endoscopicWeighted W = ∑ᶠ γ ∈ L.Γ, A.C.a γ * W γ))

end Langlands.Stabilization.Geometric
