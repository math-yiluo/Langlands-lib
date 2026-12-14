import Langlands.Representation.RealReductive.ZuckermanNumeratorPairing
import Langlands.Representation.RealReductive.CompactNumeratorOrbit
import Langlands.Representation.RealReductive.CompactHighestTest
import Langlands.Representation.RealReductive.BlattnerModel

/-! # The Blattner spectrum from cohomological concentration -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair RealReductiveGroup Module
open private verma_finite_weights weightBasis_apply from
  Langlands.Representation.RealReductive.ZuckermanVermaAdmissible

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)
  {X₀ : 𝔱} (hX : R.IsRegularElement 𝔱 X₀)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : Δ = R.positiveRootsOf 𝔱 X₀) (lam : 𝔱 →ₗ[ℝ] ℂ)

local notation "t" => R.complexCartanInK ht
local notation "d" => R.compactCartanLowestVermaAction Δ X₀ lam
local notation "hd" => (Exists.intro X₀ (And.intro hX hΔ) : R.IsPositiveSystem 𝔱 Δ)
local notation "q" => Finset.card (R.compactPositiveRootsFinset ht hd)
local notation "e" => R.compactWeightEquiv ht

/-- The compact Cartan construction in degree equal to the number of positive
compact roots, bundled as a module for the full Harish-Chandra pair. -/
def middleVermaModule : GKModule.{u,v,max u v} R :=
  let X := lowestVermaModule R Δ X₀ lam t q
  ⟨X.Space, X.groupAction, X.lieAction, X.isGKModule⟩

local notation "X" => middleVermaModule R ht hX hΔ lam

theorem middleVermaModule_central (hI : R.IsInnerType) (z : R.envelopingCenter) :
    envelopingAction (X).lieAction z = algebraMap ℂ (Module.End ℂ (X).Space)
      (R.compactCartanCentralCharacter ht hd lam z) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact lowestVermaModule_central R t q hI ht hd hX hΔ lam z

variable [ConnectedSpace G]

theorem middleVermaModule_admissible : (X).IsAdmissible :=
  lowestVermaModule_admissible R ht hX hΔ lam q

set_option maxHeartbeats 800000 in
private theorem middle_finite_test (E : ModuleRep.{v,u,u} R.compactPair)
    [FiniteDimensional ℂ E.Space] :
    FiniteDimensional ℂ (E.groupAction.IntertwiningMap (X).compactAction) := by
  have hτ : R.IsKTypeDifferential E.groupAction E.lieAction :=
    ⟨E.isGKModule.2.1, E.isGKModule.2.2.1⟩
  obtain ⟨J, _, b, wt, hb⟩ := hτ.exists_cartan_weightBasis ht
  obtain ⟨n, a, α, -, -, ha⟩ := R.exists_compactQuotientRootBasis ht X₀ hX
  have h := hom_weight_formula ((d).comp R.kAlgebra.incl) E.lieAction t b (fun j => e (wt j))
    (weightBasis_apply R ht E b wt hb) (verma_finite_weights R ht hX hΔ lam)
  have hc := cochain_weight_formula (homAction d E) t q a (fun i => e (α i)) ha (fun χ => (h χ).1)
  exact finite_compactIntertwiners d E t q hc.1

set_option maxHeartbeats 1600000 in
/-- The Blattner spectrum follows from concentration of the relative Lie algebra
cohomology tests with irreducible compact differential. -/
theorem middleVermaModule_spectrum (hp : R.positiveRootsOfForm 𝔱 lam = Δ)
    (hv : ∀ (E : ModuleRep.{v,u,u} R.compactPair) [FiniteDimensional ℂ E.Space],
      IsIrreducibleLieRepresentation E.lieAction →
      ∀ i, i ≠ q → Subsingleton (relativeLieAlgebraCohomology (homAction d E) t i)) :
    R.HasBlattnerSpectrum 𝔱 lam (X).lieAction := by
  classical
  unfold HasBlattnerSpectrum
  rw [hp]
  refine ⟨fun s => R.compactWeylOnWeights ht s, R.compactWeylSign ht,
    fun n hn hn' => ⟨R.compactWeylOnWeights_mk ht n hn', R.compactWeylSign_mk ht n hn⟩, ?_⟩
  intro ν
  dsimp only
  rw [← R.compactCartanKHighestWeightSpace_restrict ht]
  have hσ : R.IsKTypeDifferential (X).compactAction ((X).lieAction.comp R.kAlgebra.incl) :=
    ⟨(X).compatible.2.1, fun γ Y => (X).compatible.2.2.1 γ Y⟩
  by_cases hν : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν
  · obtain ⟨E, _, hi, x, hx, hw⟩ := R.exists_compactHighestTest ht hd hν
    have hτ : R.IsKTypeDifferential E.groupAction E.lieAction :=
      ⟨E.isGKModule.2.1, E.isGKModule.2.2.1⟩
    let ev := compactHighestEvaluation ht hσ hd hτ hi hx hw (X).compatible.1
    let := middle_finite_test R ht hX hΔ lam E
    refine ⟨Module.Finite.equiv ev, fun hn => (hn hν).elim, fun _ => ?_⟩
    refine (congrArg (Nat.cast : ℕ → ℤ) ev.finrank_eq.symm).trans ?_
    let : Finite (R.compactWeylGroup 𝔱) := R.finite_compactWeylGroup_of_isCompactCartan ht
    let := Fintype.ofFinite (R.compactWeylGroup 𝔱)
    obtain ⟨J, _, b, wt, hb⟩ := hτ.exists_cartan_weightBasis ht
    exact multiplicity_eq_orbit_sum R ht hX hΔ lam E b wt hb (hv E hi)
      (fun s => R.compactWeylOnWeights ht s (ν + rho (R.compactPositiveRoots Δ)))
      (R.compactWeylSign ht) (R.compactNumerator_eq_signed ht hd b wt hb hτ hi hν
        ((Submodule.ne_bot_iff _).mpr ⟨x, hw, hx⟩))
  · have hz := R.compactHighest_eq_bot_of_not_dominantIntegral ht hd hσ (X).compatible.1 hν
    exact ⟨Submodule.finiteDimensional_of_le hz.le, fun _ => hz, fun hn => (hν hn).elim⟩

end Langlands.RealReductive.Zuckerman
