import Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeInputs
import Langlands.Automorphic.CuspidalArchimedeanPlaceComponent

/-! # Admissibility of Harris automorphic forms at a fixed level and infinitesimal character

Let `A` be a division algebra, `χ₀` a character of the positive real scalars, `J` a compact
open subgroup of `GG(𝔸_f)` and `c` a function on the centre of `U(𝔤_ℂ)`. The statement
`HarrisAutomorphicLevelAdmissibleStatement` says that every subspace of `𝒜_χ₀` consisting of
`J`-fixed forms on which each `z` in the centre of `U(𝔤_ℂ)` acts by the scalar `c z` is
admissible for `K_∞`: for every continuous finite-dimensional matrix representation `τ` of `K_∞`,
the `K_∞`-intertwiners from `τ` into the subspace form a finite-dimensional space
(Harish-Chandra's finiteness theorem in the form of Borel–Jacquet, *Automorphic forms and
automorphic representations*, Corvallis 1979, §4.3(i)).

This file states the proposition and does not prove it.
See `HarrisAutomorphicLevelAdmissible.md`.
-/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 128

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

/-- **Admissibility at a fixed level and infinitesimal character.** Let `A` be a division
algebra, `χ₀` a character of the positive real scalars, `J` a compact open subgroup of
`GG(𝔸_f)` and `c` a function on the centre of `U(𝔤_ℂ)`. A subspace `W` of the automorphic
forms contained in `𝒜_χ₀`, consisting of `J`-fixed forms on which every `z` in the centre of
`U(𝔤_ℂ)` acts by the scalar `c z`, is admissible for the action of `K_∞` by right
translation. -/
def HarrisAutomorphicLevelAdmissibleStatement : Prop :=
  ∀ (_hdiv : D.IsDivision) (χ₀ : positiveRealScalars →* ℂˣ)
    (J : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)
    (c : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra) → ℂ)
    (W : Submodule ℂ (D.automorphicForms C)),
    W ≤ D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀ →
    (∀ φ ∈ W, ∀ g ∈ J.subgroup, D.automorphicFiniteAction C g φ = φ) →
    (∀ φ ∈ W,
      ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra),
        UniversalEnvelopingAlgebra.lift ℂ (D.automorphicLie C) z φ = c z • φ) →
    Langlands.Automorphic.PlaceComponent.IsAdmissible (D.automorphicKAction C) W

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
