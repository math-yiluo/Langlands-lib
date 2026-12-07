import Langlands.Shimura.PEL.HarrisAutomorphicLevelAdmissible
import Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction
import Langlands.Shimura.PEL.HarrisGKDeterminationGeometry
import Langlands.Shimura.Unitary.SimilitudeAutomorphicGKModule
import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction
import Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite

/-! # Finite length of Harris automorphic forms from admissibility and Harish-Chandra finiteness

The statement `HarrisAutomorphicCharacterFiniteLengthReductionStatement` says that
`HarrisAutomorphicCharacterFiniteLengthStatement` (an independent family of nonzero
`(𝔤_ℂ, K_∞)`-submodules of `𝒜_χ₀` of `J`-fixed forms with infinitesimal character `c` is finite)
follows from two inputs:

* `HarrisAutomorphicLevelAdmissibleStatement`: the `J`-fixed forms of `𝒜_χ₀` with infinitesimal
  character `c` form an admissible `K_∞`-module;
* `HarrisGKFinitenessStatement`: up to isomorphism there are finitely many irreducible admissible
  `(𝔤_ℂ, K_∞)`-modules with infinitesimal character `c`.

The theorem `harrisAutomorphicCharacterFiniteLength_of_levelAdmissible` proves it by applying
`Langlands.Archimedean.finite_of_iSupIndep_of_isAdmissible` to the subspace of `J`-fixed forms of
`𝒜_χ₀` with infinitesimal character `c`, with the compact group
`KottwitzReal.harrisCompactFactor D C`: every `k ∈ K_∞` is a positive real scalar times an element
of this compact group, and the scalar acts on `𝒜_χ₀` through `χ₀`.

See `HarrisAutomorphicCharacterFiniteLengthReduction.md`.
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

/-- **Reduction of finite length to admissibility and Harish-Chandra finiteness.** If the
`J`-fixed forms of `𝒜_χ₀` with infinitesimal character `c` are admissible for `K_∞`
(`HarrisAutomorphicLevelAdmissibleStatement`), and finitely many irreducible admissible
`(𝔤_ℂ, K_∞)`-modules represent those with a given infinitesimal character
(`HarrisGKFinitenessStatement`), then independent families of nonzero `(𝔤_ℂ, K_∞)`-submodules
of `𝒜_χ₀` of `J`-fixed forms with infinitesimal character `c` are finite
(`HarrisAutomorphicCharacterFiniteLengthStatement`). -/
def HarrisAutomorphicCharacterFiniteLengthReductionStatement : Prop :=
  HarrisAutomorphicLevelAdmissibleStatement D C →
    HarrisGKFinitenessStatement.{0, 0, 0, 0} D C →
      HarrisAutomorphicCharacterFiniteLengthStatement D C

/-- Proof of `HarrisAutomorphicCharacterFiniteLengthReductionStatement`. -/
theorem harrisAutomorphicCharacterFiniteLength_of_levelAdmissible :
    HarrisAutomorphicCharacterFiniteLengthReductionStatement D C := by
  intro hA hGK hdiv χ₀ J c ι M hind hne hχ hK hL hJ hc
  -- the `J`-fixed forms of `𝒜_χ₀` with infinitesimal character `c`
  let W : Submodule ℂ (D.automorphicForms C) :=
    { carrier := {φ | φ ∈ D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀ ∧
        (∀ g ∈ J.subgroup, D.automorphicFiniteAction C g φ = φ) ∧
        ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra),
          UniversalEnvelopingAlgebra.lift ℂ (D.automorphicLie C) z φ = c z • φ}
      add_mem' := by
        rintro φ ψ ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩
        refine ⟨Submodule.add_mem _ h₁ h₁', fun g hg => ?_, fun z => ?_⟩
        · rw [map_add, h₂ g hg, h₂' g hg]
        · rw [map_add, h₃ z, h₃' z, smul_add]
      zero_mem' :=
        ⟨Submodule.zero_mem _, fun g _ => map_zero _, fun z => by rw [map_zero, smul_zero]⟩
      smul_mem' := by
        rintro a φ ⟨h₁, h₂, h₃⟩
        refine ⟨Submodule.smul_mem _ a h₁, fun g hg => ?_, fun z => ?_⟩
        · rw [map_smul, h₂ g hg]
        · rw [map_smul, h₃ z, smul_comm] }
  have hadm := hA hdiv χ₀ J c W (fun φ hφ => hφ.1) (fun φ hφ => hφ.2.1) (fun φ hφ => hφ.2.2)
  have : Module.Finite ℚ A := D.finite_rat
  have : CompactSpace (harrisCompactFactor D C) := compactSpace_harrisCompactFactor D C
  let ι₀ : harrisCompactFactor D C →* D.archimedeanCentralizer C := Subgroup.inclusion inf_le_left
  have hι₀ : Continuous ι₀ := continuous_induced_rng.2 continuous_subtype_val
  refine finite_of_iSupIndep_of_isAdmissible (D.archimedeanPair C) ι₀ hι₀
    (D.automorphicKAction C) (D.automorphicLie C) W c
    (fun _ hN => CentralSimpleUnitaryData.isGKModule_restrict hN) hadm ?_ (hGK c) M hind hne
    (fun i φ hφ => ⟨hχ i hφ, fun g hg => hJ i φ hφ g hg, fun z => hc i φ hφ z⟩)
    (fun i => ⟨hK i, hL i⟩) hc
  -- every `k ∈ K_∞` acts on `W` as a scalar times an element of the compact factor
  intro k
  let r : positiveRealScalars :=
    ⟨scale D.rationalInvolution k.val, scale_mem_positiveRealScalars D.rationalInvolution k.val⟩
  let k₀ : harrisCompactFactor D C :=
    ⟨(normalized D.rationalInvolution k.val).val, normalized_mem_harrisCompactFactor D C k⟩
  refine ⟨k₀, (χ₀ r : ℂ), fun w hw => ?_⟩
  have hk : k = ι₀ k₀ * D.positiveRealScalarStabilizer C r := by
    rw [← (D.positiveRealScalarStabilizer_commute C r (ι₀ k₀)).eq]
    exact Subtype.ext (scalarPoint_mul_normalized D.rationalInvolution k.val).symm
  have hr : D.automorphicKAction C (D.positiveRealScalarStabilizer C r) w = (χ₀ r : ℂ) • w :=
    hw.1 r
  rw [hk, map_mul, Module.End.mul_apply, hr, map_smul]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
