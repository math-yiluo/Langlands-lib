import Langlands.Representation.RealReductive.StrictCoinvariantSquareIntegrabilityStatement
import Langlands.Representation.RealReductive.LanglandsClassification.StrictExponentSquareIntegrability
import Langlands.Representation.RealReductive.MinimalParabolicPairExistence
import Langlands.Representation.RealReductive.GKCompositionFactorSum

/-! # Strict coinvariant inequalities and normalized exponents -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Strict positivity of the real parts of the normalized ordinary coinvariant
exponents on every nonzero closed chamber direction for each minimal pair. -/
def GKModule.HasPositiveSplitExponents (X : GKModule.{u,v,w} R) : Prop :=
  ∀ P : ParabolicPair R, P.IsMinimal → ∀ ν ∈ X.splitCoinvariantExponents P,
    ∀ H ∈ P.closedPositiveChamber, H ≠ 0 → 0 < (ν H).re

/-- Pull back a simultaneous quotient eigenfunctional, restoring the half-sum. -/
theorem GKModule.HasStrictCoinvariants.positiveSplitExponents {X : GKModule.{u,v,w} R}
    (hs : X.HasStrictCoinvariants) : X.HasPositiveSplitExponents := by
  intro P hP ν hν H hH hne
  have hproper : X.splitCharacterRelations P ν ≠ ⊤ := hν
  obtain ⟨f, hf, hker⟩ :=
    (X.splitCharacterRelations P ν).exists_dual_map_eq_bot_of_lt_top hproper.lt_top inferInstance
  have hle : X.splitCharacterRelations P ν ≤ LinearMap.ker f := by
    rw [← Submodule.comap_bot, ← Submodule.map_le_iff_le_comap, hker]
  have hw := (X.splitCharacterRelations_le_ker_iff P ν f).mp hle
  let N := X.nilradicalPower P 1
  let g := f.comp N.mkQ
  have hg : g ≠ 0 := by
    intro hz
    apply hf
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := N.mkQ_surjective q
    exact LinearMap.congr_fun hz x
  have hk : N ≤ g.ker := by
    intro x hx
    change f (N.mkQ x) = 0
    have hzero : N.mkQ x = 0 := LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])
    rw [hzero, map_zero]
  let η : P.splitPart →ₗ[ℝ] ℂ := (show P.splitPart →ₗ[ℝ] ℂ from ν) +
    Complex.ofRealCLM.toLinearMap.comp P.rho
  have hlt := hs P hP g hg hk η (fun Y x => hw Y (N.mkQ x)) H hH hne
  change P.rho H < (ν H + (P.rho H : ℂ)).re at hlt
  rwa [Complex.add_re, Complex.ofReal_re, lt_add_iff_pos_left] at hlt

/-- The strict bounds on scalar functionals are exactly positivity of the normalized
split exponents. Descent to the quotient needs no finiteness hypothesis. -/
theorem GKModule.hasStrictCoinvariants_iff (X : GKModule.{u,v,w} R) :
    X.HasStrictCoinvariants ↔ X.HasPositiveSplitExponents := by
  refine ⟨HasStrictCoinvariants.positiveSplitExponents, ?_⟩
  intro hs P hP g hg hk η hw H hH hne
  let N := X.nilradicalPower P 1
  let f := N.liftQ g hk
  have hf : f ≠ 0 := by
    intro hz
    apply hg
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun hz (N.mkQ x)
  let ν := (show P.ComplexDual from η) - ParabolicPair.ComplexDual.ofReal (P := P) P.rho
  have hν : ν ∈ X.splitCoinvariantExponents P := by
    apply X.mem_splitCoinvariantExponents_of_map P ν hf
    intro Y q
    obtain ⟨x, rfl⟩ := N.mkQ_surjective q
    change _ = (η Y - (P.rho Y : ℂ) + (P.rho Y : ℂ)) • g x
    rw [sub_add_cancel]
    exact hw Y x
  have hpos := hs P hP ν hν H hH hne
  change 0 < (η H - (P.rho H : ℂ)).re at hpos
  rwa [Complex.sub_re, Complex.ofReal_re, sub_pos] at hpos

/-- The strict coinvariant criterion follows from scalar coefficient asymptotics. -/
theorem strictCoinvariantSquareIntegrability_of_asymptotics
    (hAsym : CoefficientAsymptoticsStatement.{u,v}) (R : RealReductiveGroup 𝔸 G) :
    StrictCoinvariantSquareIntegrabilityStatement.{u,v,w} R := by
  intro hR hZ π hirr hunit ρ d h hs _ _ m hm
  refine ⟨fun g => hunit g, ?_⟩
  intro x hx y hy
  have hadm := R.isAdmissible_of_isIrreducible_isUnitary π hirr hunit
  let X := GKModule.ofRepresentation π.toFrechet ρ d h
  have hX : X.IsIrreducible := isIrreducibleGKModule_of_isHarishChandraModuleOf hadm hirr h
  have hA : X.IsAdmissible := isAdmissibleGKModule_of_isHarishChandraModuleOf hadm h
  obtain ⟨P, hP⟩ := exists_minimalParabolicPair R
  have he := harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadm
  exact memLp_coefficient_of_strict_exponents hAsym hR hZ X hX hA P hP
    ((X.hasStrictCoinvariants_iff.mp hs) P hP) h hadm (fun k => hunit k)
    X.isEquivalent_refl m hm ⟨x, he.symm ▸ hx⟩ ⟨y, he.symm ▸ hy⟩

end Langlands.RealReductive
