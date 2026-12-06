import Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeStatement
import Langlands.Representation.Archimedean.GKModule

/-! # Inputs of Matsushima's formula for the Hecke multiplicities of Harris automorphic forms

Three analytic propositions about the Harris similitude group `GG` of a division algebra which,
together with the infinitesimal character of irreducible admissible Hilbert representations
and Wigner's lemma (`HarrisFinitePartInfinitesimalCharacterStatement` and
`HarrisCohomologyInfinitesimalCharacterStatement`), are the analytic inputs of Matsushima's
formula `CMHarrisAutomorphicMatsushimaHeckeStatement`:

* `HarrisAutomorphicCharacterSpectralDecompositionStatement`: the automorphic forms `𝒜_χ₀` on
  which the positive real scalars act by a character `χ₀` are the algebraic direct sum of the
  images of injective intertwiners `(P_t)_K ⊗ U_t → 𝒜_χ₀`, where `P_t` is an irreducible
  admissible Hilbert representation of `GG(ℝ)`, unitary on the norm-one slice and with a
  central character, and `U_t` is an irreducible admissible representation of `GG(𝔸_f)`
  (Gelfand–Piatetski-Shapiro; Borel–Jacquet 1979, §4.6);
* `HarrisAutomorphicCharacterFiniteLengthStatement`: an independent family of nonzero
  `(𝔤_ℂ, K_∞)`-submodules of `𝒜_χ₀` consisting of forms fixed by a compact open subgroup `J`
  on which the centre of `U(𝔤_ℂ)` acts by fixed scalars is finite (Harish-Chandra's finiteness
  theorem; Borel–Jacquet 1979, §4.3(i) and §4.6);
* `HarrisRealFinitePartIrreducibilityStatement`: under the rank alternative, the
  `K_∞`-finite vectors of an irreducible admissible Hilbert representation of `GG(ℝ)` with a
  central character form an irreducible `(𝔤_ℂ, K_∞)`-module (Harish-Chandra).

This file states them and does not prove them. See `HarrisCMAutomorphicMatsushimaHeckeInputs.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 128

namespace Langlands.Shimura.KottwitzReal

open Algebra NumberField Langlands.Archimedean

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- **Harish-Chandra's irreducibility of the `K_∞`-finite vectors.** Assume the Harris rank
alternative (`3 ≤ n` or a real place other than the distinguished one). The `K_∞`-finite vectors
of an irreducible admissible Hilbert representation of `GG(ℝ)` with a central character form an
irreducible `(𝔤_ℂ, K_∞)`-module. -/
def HarrisRealFinitePartIrreducibilityStatement : Prop :=
  (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) →
  ∀ (ω : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
    (P : RealRepresentation.{u,v,w,h} D C),
    HasCentralCharacter D.rationalInvolution P.linearAction ω →
    IsIrreducibleGKModule P.compactAction P.lie

end Langlands.Shimura.KottwitzReal

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra KottwitzReal Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

open scoped Classical in
/-- **Discrete decomposition of the automorphic forms of a positive real central character.**
Let `A` be a division algebra and `χ₀` a character of the positive real scalars. The space
`𝒜_χ₀` of automorphic forms on which the positive real scalars act through `K_∞` by `χ₀` is the
internal direct sum of the ranges of injective linear maps
`Ψ_t : (P_t)_K ⊗ U_t → 𝒜_χ₀` indexed by a type `T`, where `P_t` is an irreducible admissible
Hilbert representation of `GG(ℝ)`, unitary on the norm-one slice and with a central character,
`U_t` carries an irreducible admissible representation `σ_t` of `GG(𝔸_f)`, and `Ψ_t`
intertwines `P_t(k) ⊗ 1` with right translation by `k ∈ K_∞`, `P_t(X) ⊗ 1` with the action of
`X ∈ 𝔤_ℂ`, and `1 ⊗ σ_t(g)` with right translation by `g ∈ GG(𝔸_f)`. -/
def HarrisAutomorphicCharacterSpectralDecompositionStatement : Prop :=
  ∀ (_hdiv : D.IsDivision) (χ₀ : positiveRealScalars →* ℂˣ),
  ∃ (T : Type) (P : T → RealRepresentation.{0,0,0,0} D C) (U : T → Type)
    (_ : ∀ t, AddCommGroup (U t)) (_ : ∀ t, Module ℂ (U t))
    (σU : ∀ t, Representation ℂ D.rationalInvolution.FiniteAdelicPoints (U t))
    (Ψ : ∀ t, (P t).finitePart.toSubmodule ⊗[ℂ] U t →ₗ[ℂ]
      D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀),
    (∀ t, (P t).IsUnitaryOnNormOne ∧
      (∃ ω : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ,
        HasCentralCharacter D.rationalInvolution (P t).linearAction ω) ∧
      Langlands.IsAdmissible (σU t) ∧ (σU t).IsIrreducible ∧ Function.Injective (Ψ t) ∧
      (∀ k : D.archimedeanCentralizer C,
        Ψ t ∘ₗ ((P t).compactAction k).rTensor (U t) =
          D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C) χ₀
            (D.positiveRealScalarStabilizer_commute C) k ∘ₗ Ψ t) ∧
      (∀ X : D.complexLieAlgebra,
        Ψ t ∘ₗ ((P t).lie X).rTensor (U t) =
          D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) χ₀
            (D.positiveRealScalarStabilizer_ad C) X ∘ₗ Ψ t) ∧
      ∀ g : D.rationalInvolution.FiniteAdelicPoints,
        Ψ t ∘ₗ (σU t g).lTensor (P t).finitePart.toSubmodule =
          D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) χ₀ g ∘ₗ
            Ψ t) ∧
    DirectSum.IsInternal fun t => LinearMap.range (Ψ t)

/-- **Finite length at a fixed level and infinitesimal character.** Let `A` be a division
algebra, `χ₀` a character of the positive real scalars, `J` a compact open subgroup of
`GG(𝔸_f)` and `c` a function on the centre of `U(𝔤_ℂ)`. An independent family of nonzero
subspaces of the automorphic forms, each contained in `𝒜_χ₀`, stable under `K_∞` and `𝔤_ℂ`, and
consisting of `J`-fixed forms on which every `z` in the centre of `U(𝔤_ℂ)` acts by the scalar
`c z`, is indexed by a finite type. -/
def HarrisAutomorphicCharacterFiniteLengthStatement : Prop :=
  ∀ (_hdiv : D.IsDivision) (χ₀ : positiveRealScalars →* ℂˣ)
    (J : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)
    (c : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra) → ℂ)
    {ι : Type} (M : ι → Submodule ℂ (D.automorphicForms C)),
    iSupIndep M → (∀ i, M i ≠ ⊥) →
    (∀ i, M i ≤ D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀) →
    (∀ i (k : D.archimedeanCentralizer C), ∀ φ ∈ M i, D.automorphicKAction C k φ ∈ M i) →
    (∀ i (X : D.complexLieAlgebra), ∀ φ ∈ M i, D.automorphicLie C X φ ∈ M i) →
    (∀ i, ∀ φ ∈ M i, ∀ g ∈ J.subgroup, D.automorphicFiniteAction C g φ = φ) →
    (∀ i, ∀ φ ∈ M i,
      ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra),
        UniversalEnvelopingAlgebra.lift ℂ (D.automorphicLie C) z φ = c z • φ) →
    Finite ι

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
