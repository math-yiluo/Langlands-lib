import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.HarmonicAnalysis.UnitConjugation.CartanOrbitalMajorant
import Langlands.HarmonicAnalysis.UnitConjugation.HoweLocalFourierConstancy
import Langlands.HarmonicAnalysis.UnitConjugation.OrbitalPolynomialConstancy
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanNeighborhood
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupInvariantDistribution

/-! # Uniform Fourier equality on a regular Cartan slice -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Function MeasureTheory QuotientIntegration Set
open scoped _root_.Topology

universe u v

section Distribution

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]
  [TopologicalSpace A] [IsTopologicalRing A] (x : A)

local notation "C" => Subalgebra.centralizer F (Set.singleton x)
local notation "H" => conjugationCentralizer x
local notation "Q" => LeftQuotient H

private def cartanOrbitalDistribution [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    (hC : ∀ a b : C, a * b = b * a) (y : C) (ν : Measure Q)
    (hν : ∀ f : SchwartzBruhat A,
      Integrable (fun q : Q => f (cartanOrbitalPoint F x hC (q, y))) ν) : Distribution A where
  toFun f := ∫ q, f (cartanOrbitalPoint F x hC (q, y)) ∂ν
  map_add' f g := by
    change (∫ q, f (cartanOrbitalPoint F x hC (q, y)) +
      g (cartanOrbitalPoint F x hC (q, y)) ∂ν) = _
    exact integral_add (hν f) (hν g)
  map_smul' c f := by
    change (∫ q, c • f (cartanOrbitalPoint F x hC (q, y)) ∂ν) = _
    exact integral_smul c _

private theorem cartanOrbitalDistribution_mem_subgroupInvariantSupportedIn
    [MeasurableSpace (LeftQuotient (conjugationCentralizer x))] [BorelSpace Q]
    (hC : ∀ a b : C, a * b = b * a) (y : C) (ν : Measure Q)
    (Γ : Subgroup Aˣ) (hInv : ∀ g ∈ Γ, MeasurePreserving (rightTranslate H g) ν ν)
    (hν : ∀ f : SchwartzBruhat A,
      Integrable (fun q : Q => f (cartanOrbitalPoint F x hC (q, y))) ν)
    (ω : Set A) (hy : (y : A) ∈ ω) :
    cartanOrbitalDistribution x hC y ν hν ∈ subgroupInvariantSupportedIn Γ ω := by
  constructor
  · change IsSubgroupConjugationInvariant Γ (cartanOrbitalDistribution x hC y ν hν)
    rw [isSubgroupConjugationInvariant_iff]
    intro g hg f
    have h (q : Q) : (Hecke.TestFunction.pullback (conjugationHomeomorph g) f)
        (cartanOrbitalPoint F x hC (q, y)) =
        f (cartanOrbitalPoint F x hC (rightTranslate H g⁻¹ q, y)) := by
      induction q using Quotient.inductionOn with
      | h u =>
        change (Hecke.TestFunction.pullback (conjugationHomeomorph g) f)
          (cartanOrbitalPoint F x hC (leftQuotientMap H u, y)) =
          f (cartanOrbitalPoint F x hC (rightTranslate H g⁻¹ (leftQuotientMap H u), y))
        have hq : rightTranslate H g⁻¹ (leftQuotientMap H u) = leftQuotientMap H (u * g⁻¹) :=
          rightTranslate_mk H g⁻¹ u
        simp only [Hecke.TestFunction.pullback_apply, hq, cartanOrbitalPoint_mk,
          conjugationHomeomorph_apply, mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
    change (∫ q, (Hecke.TestFunction.pullback (conjugationHomeomorph g) f)
      (cartanOrbitalPoint F x hC (q, y)) ∂ν) = _
    simp_rw [h]
    exact (hInv g⁻¹ (Γ.inv_mem hg)).integral_comp (rightTranslate H g⁻¹).measurableEmbedding
      (fun q => f (cartanOrbitalPoint F x hC (q, y)))
  · intro f hf
    change (∫ q, f (cartanOrbitalPoint F x hC (q, y)) ∂ν) = 0
    have hz (q : Q) : f (cartanOrbitalPoint F x hC (q, y)) = 0 := by
      apply hf
      apply subset_closure
      induction q using Quotient.inductionOn with
      | h g =>
        exact mem_conjugationSaturation_iff.mpr ⟨g⁻¹, y, hy, by simp [cartanOrbitalPoint]⟩
    simp_rw [hz, integral_zero]

end Distribution

/-- On one Cartan neighborhood, all orbital pullbacks have base-orbit
majorants. On a smaller neighborhood, the orbital Fourier evaluations agree
with those at the base point for all tests supported in a specified compact set. -/
def CartanOrbitalFourierConstancyStatement : Prop :=
  LieAlgebraHoweFinitenessStatement.{u, v} →
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    haveI := IsModuleTopology.isTopologicalRing F A
    ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A)
      (hs : B.IsSymm) (hnd : B.Nondegenerate) (μ : AdditiveHaarMeasure A)
      (x : A), x ∈ regularSet F A →
      let C := Subalgebra.centralizer F ({x} : Set A)
      let xC : C := ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩
      let H := conjugationCentralizer x
      let Q := LeftQuotient H
      ∀ (hC : ∀ y z : C, y * z = z * y) [MeasurableSpace Q] [BorelSpace Q]
        (ν : Measure Q) (_hInv : ∀ g : Aˣ, MeasurePreserving (rightTranslate H g) ν ν)
        (hconv : OrbitalIntegralConverges x ν) (K : Set A), IsCompact K →
        ∃ U : Set C, U ∈ 𝓝 xC ∧ (∀ y ∈ U, (y : A) ∈ regularSet F A) ∧
          (∀ f : SchwartzBruhat A, ∃ m : SchwartzBruhat A,
            ∀ y ∈ U, ∀ q : Q, ‖f (cartanOrbitalPoint F x hC (q, y))‖ ≤ ‖orbitalIntegrand x m q‖) ∧
          ∀ y ∈ U, ∀ f : SchwartzBruhat A, support (f : A → ℂ) ⊆ K →
            (∫ q, pairingFourierSB ψ hs hnd μ f (cartanOrbitalPoint F x hC (q, y)) ∂ν) =
              distributionFourier ψ hs hnd μ (orbitalDistribution x ν hconv) f

/-- The Cartan constancy argument only uses Howe finiteness for the subgroup
under which the quotient measure is right invariant. -/
def SubgroupCartanOrbitalFourierConstancyStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    haveI := IsModuleTopology.isTopologicalRing F A
    ∀ (Γ : Subgroup Aˣ),
    (∀ (ω : Set A), IsCompact ω → ∀ (L : AddSubgroup A), IsOpen (L : Set A) →
      FiniteDimensional ℂ ((subgroupInvariantSupportedIn Γ ω).map (restrictToLatticeTests L))) →
    ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A)
      (hs : B.IsSymm) (hnd : B.Nondegenerate) (μ : AdditiveHaarMeasure A)
      (x : A), x ∈ regularSet F A →
      let C := Subalgebra.centralizer F ({x} : Set A)
      let xC : C := ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩
      let H := conjugationCentralizer x
      let Q := LeftQuotient H
      ∀ (hC : ∀ y z : C, y * z = z * y) [MeasurableSpace Q] [BorelSpace Q]
        (ν : Measure Q) (_hInv : ∀ g ∈ Γ, MeasurePreserving (rightTranslate H g) ν ν)
        (hconv : OrbitalIntegralConverges x ν) (K : Set A), IsCompact K →
        ∃ U : Set C, U ∈ 𝓝 xC ∧ (∀ y ∈ U, (y : A) ∈ regularSet F A) ∧
          (∀ f : SchwartzBruhat A, ∃ m : SchwartzBruhat A,
            ∀ y ∈ U, ∀ q : Q, ‖f (cartanOrbitalPoint F x hC (q, y))‖ ≤ ‖orbitalIntegrand x m q‖) ∧
          ∀ y ∈ U, ∀ f : SchwartzBruhat A, support (f : A → ℂ) ⊆ K →
            (∫ q, pairingFourierSB ψ hs hnd μ f (cartanOrbitalPoint F x hC (q, y)) ∂ν) =
              distributionFourier ψ hs hnd μ (orbitalDistribution x ν hconv) f

theorem subgroupCartanOrbitalFourierConstancy :
    SubgroupCartanOrbitalFourierConstancyStatement.{u, v} := by
  classical
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _
  have := IsModuleTopology.isTopologicalRing F A
  intro Γ hHowe ψ B hs hnd μ x hx
  dsimp only
  intro hC _ _ ν hInv hconv K hK
  let C := Subalgebra.centralizer F ({x} : Set A)
  let H := conjugationCentralizer x
  let Q := LeftQuotient H
  let xC : C := ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have : IsModuleTopology F C := isModuleTopology_submodule C.toSubmodule
  have : T2Space A := t2Space_of_finiteDimensional F A
  have : CompactOpenExhaustion A := compactOpenExhaustion_of_finiteDimensional F A
  obtain ⟨ι, hι, b, z, d, hz, hb⟩ := (regularCartanNeighborhood F A x hx).1
  let : Fintype ι := hι
  obtain ⟨U₀, hU₀, hMaj⟩ := cartanOrbitalMajorant F A x hC ι b z d hz hb
  have hI (y : C) (hy : y ∈ U₀) (f : SchwartzBruhat A) :
      Integrable (fun q : Q => f (cartanOrbitalPoint F x hC (q, y))) ν := by
    obtain ⟨m, hm⟩ := hMaj f
    exact (hconv m).mono
      (f.continuous.comp ((continuous_cartanOrbitalPoint F x hC).comp
        (continuous_id.prodMk continuous_const))).measurable.aestronglyMeasurable
      (ae_of_all ν (hm y hy))
  let T (y : C) : Distribution A :=
    if hy : y ∈ U₀ then cartanOrbitalDistribution x hC y ν (hI y hy) else 0
  let T₀ := orbitalDistribution x ν hconv
  have hT (y : C) (hy : y ∈ U₀) (f : SchwartzBruhat A) :
      T y f = ∫ q, f (cartanOrbitalPoint F x hC (q, y)) ∂ν := by
    simp only [T, dite_eq_left hy]
    rfl
  have hCpt : LocallyCompactSpace C := locallyCompactSpace_of_finiteDimensional F C
  obtain ⟨W, hW, hWx⟩ := exists_compact_mem_nhds xC
  let ω : Set A := Subtype.val '' W
  have hTω : ∀ᶠ y : C in 𝓝 xC, T y ∈ subgroupInvariantSupportedIn Γ ω := by
    filter_upwards [hU₀, hWx] with y hy hWy
    simp only [T, dite_eq_left hy]
    exact cartanOrbitalDistribution_mem_subgroupInvariantSupportedIn x hC y ν Γ hInv
      (hI y hy) ω ⟨y, hWy, rfl⟩
  have hEq (f : SchwartzBruhat A) : ∀ᶠ y : C in 𝓝 xC, T y f = T₀ f := by
    have hP := (orbitalPolynomialConstancy F A C xC ι b z d hz hb).2 f
    filter_upwards [hU₀, hP] with y hy h
    rw [hT y hy, orbitalDistribution_apply]
    apply integral_congr_ae
    filter_upwards [] with q
    induction q using Quotient.inductionOn with
    | h g =>
      change f (((g⁻¹ : Aˣ) : A) * (y : A) * (g : A)) =
        f (((g⁻¹ : Aˣ) : A) * x * (g : A))
      simpa only [conjugationLinearEquiv_apply, inv_inv] using h g⁻¹
  have hBase : T xC = T₀ := LinearMap.ext fun f => (hEq f).self_of_nhds
  have hT₀ : T₀ ∈ subgroupInvariantSupportedIn Γ ω := hBase ▸ hTω.self_of_nhds
  let he := isSelfDualBicharacter_pairingCharacter ψ hs hnd
  have hF := eventually_eq_fourier_of_finiteDimensional_restriction ψ B hs hnd μ K
    (subgroupInvariantSupportedIn Γ ω)
    (hHowe ω (hW.image continuous_subtype_val) _ (he.isOpen_annihilator hK))
    (𝓝 xC) T₀ T hT₀ hTω hEq
  let U : Set C := {y | y ∈ U₀ ∧ (y : A) ∈ regularSet F A ∧
    ∀ f : SchwartzBruhat A, support (f : A → ℂ) ⊆ K →
      distributionFourier ψ hs hnd μ (T y) f = distributionFourier ψ hs hnd μ T₀ f}
  have hReg : ∀ᶠ y : C in 𝓝 xC, (y : A) ∈ regularSet F A :=
    continuous_subtype_val.continuousAt.eventually ((isOpen_regularSet F A).mem_nhds hx)
  refine ⟨U, ?_, fun y hy => hy.2.1, ?_, ?_⟩
  · filter_upwards [hU₀, hReg, hF] with y h₀ hr hf
    exact ⟨h₀, hr, hf⟩
  · intro f
    obtain ⟨m, hm⟩ := hMaj f
    exact ⟨m, fun y hy => hm y hy.1⟩
  · intro y hy f hf
    have heq := hy.2.2 f hf
    rw [distributionFourier_apply, hT y hy.1] at heq
    exact heq

theorem cartanOrbitalFourierConstancy : CartanOrbitalFourierConstancyStatement.{u, v} := by
  intro hHowe F _ _ _ _ _ A _ _ _ _ _ _ _ _
  have := IsModuleTopology.isTopologicalRing F A
  intro ψ B hs hnd μ x hx
  dsimp only
  intro hC _ _ ν hInv hconv K hK
  have hFinite (ω : Set A) (hω : IsCompact ω) (L : AddSubgroup A) (hL : IsOpen (L : Set A)) :
      FiniteDimensional ℂ ((subgroupInvariantSupportedIn ⊤ ω).map (restrictToLatticeTests L)) := by
    rw [subgroupInvariantSupportedIn_top]
    exact hHowe F A ω hω L hL
  exact subgroupCartanOrbitalFourierConstancy F A ⊤ hFinite ψ B hs hnd μ x hx hC
    ν (fun g _ => hInv g) hconv K hK

end Langlands.HarmonicAnalysis.UnitConjugation
