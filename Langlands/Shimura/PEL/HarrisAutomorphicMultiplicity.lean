import Langlands.Shimura.PEL.HarrisKottwitzRealTests

/-! # Automorphic multiplicities of real representations of the Harris group

For a real representation `P` of the Harris similitude group `GG(ℝ)` (a
`KottwitzReal.RealRepresentation`) and a complex representation `π` of `GG(𝔸_f)` on `U`:

* `RealRepresentation.IsInfinitesimallyEquivalent P Q`: the `(𝔤, K_∞)`-modules of
  `K_∞`-finite vectors of `P` and `Q` are isomorphic;
* `automorphicMultiplicitySpace D C P π`: the linear maps `P_K ⊗ U → 𝒜(GG)` from the
  `K_∞`-finite vectors of `P` tensored with `U` to the automorphic forms that intertwine the
  actions of `K_∞`, of `𝔤_ℂ` and of `GG(𝔸_f)`;
* `automorphicMultiplicity D C P π`: its dimension, the multiplicity `m(π ⊗ P)` of Kottwitz
  (1992), §1.

See `HarrisAutomorphicMultiplicity.md`.
-/

noncomputable section

open Algebra NumberField
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RealRepresentation

variable {D C}

/-- Infinitesimal equivalence: a linear isomorphism between the `K_∞`-finite vectors of `P` and
of `Q` that intertwines the actions of `K_∞` and of `𝔤_ℂ`, i.e. an isomorphism of the
underlying `(𝔤, K_∞)`-modules. -/
def IsInfinitesimallyEquivalent (P Q : RealRepresentation.{u,v,w,h} D C) : Prop :=
  ∃ e : P.finitePart.toSubmodule ≃ₗ[ℂ] Q.finitePart.toSubmodule,
    (∀ (k : D.archimedeanCentralizer C) (x : P.finitePart.toSubmodule),
      e (P.compactAction k x) = Q.compactAction k (e x)) ∧
    ∀ (X : D.complexLieAlgebra) (x : P.finitePart.toSubmodule), e (P.lie X x) = Q.lie X (e x)

end RealRepresentation

/-- The automorphic intertwiners of `P_K ⊗ π`, given by the linear maps
`Ψ : P_K ⊗[ℂ] U → 𝒜(GG)`, from the `K_∞`-finite vectors of `P` tensored with the space of `π`
to the automorphic forms `D.automorphicForms C`, with
`Ψ ∘ (P(k) ⊗ 1) = R(k) ∘ Ψ` for `k ∈ K_∞`, `Ψ ∘ (P(X) ⊗ 1) = R(X) ∘ Ψ` for `X ∈ 𝔤_ℂ` and
`Ψ ∘ (1 ⊗ π(h)) = R(h) ∘ Ψ` for `h ∈ GG(𝔸_f)`, as a subspace of all linear maps. -/
def automorphicMultiplicitySpace (P : RealRepresentation.{u,v,w,h} D C)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U) :
    Submodule ℂ (P.finitePart.toSubmodule ⊗[ℂ] U →ₗ[ℂ] D.automorphicForms C) where
  carrier := {Ψ |
    (∀ k : D.archimedeanCentralizer C,
      Ψ ∘ₗ (P.compactAction k).rTensor U = D.automorphicKAction C k ∘ₗ Ψ) ∧
    (∀ X : D.complexLieAlgebra,
      Ψ ∘ₗ (P.lie X).rTensor U = D.automorphicLie C X ∘ₗ Ψ) ∧
    ∀ g : D.rationalInvolution.FiniteAdelicPoints,
      Ψ ∘ₗ (π g).lTensor P.finitePart.toSubmodule = D.automorphicFiniteAction C g ∘ₗ Ψ}
  zero_mem' := ⟨fun k => by simp, fun X => by simp, fun g => by simp⟩
  add_mem' := by
    rintro Ψ₁ Ψ₂ ⟨h₁K, h₁L, h₁G⟩ ⟨h₂K, h₂L, h₂G⟩
    refine ⟨fun k => ?_, fun X => ?_, fun g => ?_⟩
    · rw [LinearMap.add_comp, LinearMap.comp_add, h₁K, h₂K]
    · rw [LinearMap.add_comp, LinearMap.comp_add, h₁L, h₂L]
    · rw [LinearMap.add_comp, LinearMap.comp_add, h₁G, h₂G]
  smul_mem' := by
    rintro c Ψ ⟨hK, hL, hG⟩
    refine ⟨fun k => LinearMap.ext fun x => ?_, fun X => LinearMap.ext fun x => ?_,
      fun g => LinearMap.ext fun x => ?_⟩
    · have e := LinearMap.congr_fun (hK k) x
      change c • Ψ ((P.compactAction k).rTensor U x) = D.automorphicKAction C k (c • Ψ x)
      exact (congrArg (c • ·) e).trans
        (LinearMap.map_smul (D.automorphicKAction C k) c (Ψ x)).symm
    · have e := LinearMap.congr_fun (hL X) x
      change c • Ψ ((P.lie X).rTensor U x) = D.automorphicLie C X (c • Ψ x)
      exact (congrArg (c • ·) e).trans (LinearMap.map_smul (D.automorphicLie C X) c (Ψ x)).symm
    · have e := LinearMap.congr_fun (hG g) x
      change c • Ψ ((π g).lTensor P.finitePart.toSubmodule x) =
        D.automorphicFiniteAction C g (c • Ψ x)
      exact (congrArg (c • ·) e).trans
        (LinearMap.map_smul (D.automorphicFiniteAction C g) c (Ψ x)).symm

/-- The automorphic multiplicity `m(π ⊗ P)`: the dimension over `ℂ` of
`automorphicMultiplicitySpace D C P π` (`Module.finrank`, which is `0` for an
infinite-dimensional space). -/
def automorphicMultiplicity (P : RealRepresentation.{u,v,w,h} D C)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U) : ℕ :=
  Module.finrank ℂ (automorphicMultiplicitySpace D C P π)

end Langlands.Shimura.KottwitzReal
