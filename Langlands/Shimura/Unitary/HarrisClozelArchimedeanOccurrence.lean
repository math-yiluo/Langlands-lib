import Langlands.Shimura.Unitary.HarrisClozelArchimedeanTests
import Langlands.Shimura.Unitary.HarrisUnitaryCompactFiniteLieAction
import Langlands.Shimura.Unitary.HarrisUnitaryFiniteLevelIntertwiner

/-! # The real-place cohomological constituent in the adelic unitary quotient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open MeasureTheory NumberField Langlands.Archimedean Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj Classical InnerProductSpace Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem harrisUnitaryCompactFinite_irreducible
    {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Δ : Subgroup (HarrisUnitaryGroup n I d)} {L : HarrisUnitaryQuotientL2 n I d Δ}
    {σ : HarrisUnitaryGroup n I d →* (H →L[ℂ] H)}
    (R : HarrisUnitaryCompactFiniteRealization L σ) :
    IsIrreducibleGKModule (harrisUnitaryFinite (n := n) (I := I) (d := d) σ).toRepresentation
      R.lieAction := by
  let e := R.finiteEquiv
  have h := R.summand.irreducible
  let : Nontrivial R.summand.space := h.1
  refine ⟨e.injective.nontrivial, fun N hK hL => ?_⟩
  have hN : N.comap e.toLinearMap = ⊥ ∨ N.comap e.toLinearMap = ⊤ := by
    apply h.2
    · intro k f hf
      let k' := harrisUnitaryCompactComparison n I d k
      have he := R.finiteEquiv_compactAction k' f
      rw [ContinuousMulEquiv.symm_apply_apply] at he
      change R.finiteEquiv (R.summand.compactAction k f) ∈ N
      rw [he]
      exact hK k' _ hf
    · intro X f hf
      change R.finiteEquiv (R.summand.lieAction X f) ∈ N
      rw [← R.lieAction_finiteEquiv]
      exact hL X _ hf
  rcases hN with hN | hN
  · left
    apply Submodule.comap_injective_of_surjective (f := e.toLinearMap) e.surjective
    have he : LinearMap.ker e.toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot_of_injective (f := e.toLinearMap) e.injective
    rwa [Submodule.comap_bot, he]
  · right
    apply Submodule.comap_injective_of_surjective (f := e.toLinearMap) e.surjective
    rwa [Submodule.comap_top]

namespace CentralSimpleUnitaryData

open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Shimura.ClozelRealPlace AdelicGroupPoints

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

set_option hygiene false in
local notation "G₀" => D.rationalUnitaryGroupScheme
set_option hygiene false in
local notation "G∞" => InfiniteAdelicGroupPoints ℚ G₀
set_option hygiene false in
local notation "Gℝ" => HarrisUnitaryGroup n (E →+* ℝ) C.distinguished
set_option hygiene false in
local notation "e" => D.unitaryInfiniteChartContinuousEquiv C
set_option hygiene false in
local notation "H₀" => Lp ℂ 2 (canonicalMeasure ℚ G₀)

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (τ : G∞ →* (H →L[ℂ] H))

/-- The infinite adelic action written in the Harris matrix chart. -/
abbrev harrisUnitaryArchimedeanAction : Gℝ →* (H →L[ℂ] H) :=
  τ.comp (e).symm.toMonoidHom

set_option hygiene false in
local notation "chartAction" => D.harrisUnitaryArchimedeanAction C τ
set_option hygiene false in
local notation "V" => (harrisUnitaryFinite (n := n) (I := E →+* ℝ) (d := C.distinguished) chartAction).toSubmodule
set_option hygiene false in
local notation "ρ" => (harrisUnitaryFinite (n := n) (I := E →+* ℝ) (d := C.distinguished) chartAction).toRepresentation

private theorem harrisUnitaryArchimedeanAction_continuous (hτ : IsContinuousRepresentation τ) :
    IsContinuousRepresentation chartAction :=
  hτ.comp (((e).symm.continuous.comp continuous_fst).prodMk continuous_snd)

private theorem harrisUnitaryArchimedeanAction_irreducible (hirr : IsTopologicallyIrreducible τ) :
    IsTopologicallyIrreducible chartAction := by
  refine ⟨hirr.1, fun N hc hN => hirr.2 N hc fun g v hv => ?_⟩
  have h := hN (e g) v hv
  change τ ((e).symm (e g)) v ∈ N at h
  rwa [ContinuousMulEquiv.symm_apply_apply] at h

variable [CompleteSpace H]
  {hCST : CentralSplitTorusCharacterStatement.{0}} {hG₀ : IsConnectedReductive G₀}
  (T₀ : Subrepresentation (canonicalL2RightAction ℚ G₀ hCST hG₀))
  (J : H →L[ℂ] H₀)
  (hJ : ∀ g v, J (τ g v) = canonicalL2BoundedRightAction hG₀ (ofInfinite ℚ G₀ g) (J v))

include hJ

set_option maxHeartbeats 850000 in
/-- A real Hilbert constituent of an adelic summand has a differentiated irreducible
Harish-Chandra module for the Harris pair. The embedding is the restriction of the given
intertwiner to the compact-finite vectors. -/
theorem exists_harrisUnitaryArchimedeanEmbedding_of_intertwiner (hn : 1 < n) (hdiv : D.IsDivision)
    (hτ : IsContinuousRepresentation τ) (hu : ∀ g x y, ⟪τ g x, τ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible τ) (hJ₀ : J ≠ 0) (hJT : ∀ v, J v ∈ T₀.toSubmodule) :
    ∃ π : HarrisUnitaryLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V,
      (harrisUnitaryPair n (E →+* ℝ) C.distinguished).IsGKModule ρ π ∧
      IsIrreducibleGKModule ρ π ∧
      D.IsUnitaryArchimedeanEmbedding C hCST hG₀ T₀ ρ π (J.toLinearMap.comp (V).subtype) ∧
      ∀ (c : ℝ → Gℝ) (X : HarrisUnitaryLieAlgebra n (E →+* ℝ)),
        IsHarrisUnitaryTangent c X → ∀ v : V,
          HasDerivAt (fun t => chartAction (c t) (v : H)) (π X v : H) 0 := by
  obtain ⟨Q⟩ := D.exists_harrisUnitaryFiniteLevelIntertwiner C hdiv hG₀ τ J hJ₀ hJ
  let : DiscreteTopology Q.subgroup := Q.discrete
  let : CompactSpace (LeftQuotient Q.subgroup) := Q.compact
  obtain ⟨R⟩ := exists_harrisUnitaryCompactFiniteRealization Q.realization chartAction hn
    (fun g => hu ((e).symm g)) (D.harrisUnitaryArchimedeanAction_continuous C τ hτ)
    (D.harrisUnitaryArchimedeanAction_irreducible C τ hirr) Q.map Q.map_ne_zero Q.intertwines
  have hker : LinearMap.ker J.toLinearMap = ⊥ := by
    rcases hirr.2 (LinearMap.ker J.toLinearMap) (ContinuousLinearMap.isClosed_ker J)
        (fun g x hx => by
          change J x = 0 at hx
          change J (τ g x) = 0
          rw [hJ, hx, map_zero]) with h | h
    · exact h
    · exact (hJ₀ (ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.mp h))).elim
  have hj (g : Gℝ) (v : H) : J (chartAction g v) =
      canonicalL2RightAction ℚ G₀ hCST hG₀ (D.unitaryArchimedeanAdelic C g) (J v) := by
    change J (τ ((e).symm g) v) = _
    rw [hJ, D.ofInfinite_unitaryInfiniteChartContinuousEquiv_symm C]
    rfl
  refine ⟨R.lieAction, R.isGKModule_lieAction (D.harrisUnitaryArchimedeanAction_continuous C τ hτ),
    harrisUnitaryCompactFinite_irreducible R, ⟨?_, fun v => hJT (v : H), ?_, ?_⟩,
    fun _ _ hc v => R.hasDerivAt_lieAction hc v⟩
  · exact (LinearMap.ker_eq_bot.mp hker).comp Subtype.val_injective
  · intro k v
    exact hj k (v : H)
  · intro c X hc v
    have hd := (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (R.hasDerivAt_lieAction hc v)
    change HasDerivAt (fun t => canonicalL2RightAction ℚ G₀ hCST hG₀
      (D.unitaryArchimedeanAdelic C (c t)) (J (v : H))) (J (R.lieAction X v : H)) 0
    have hcurve : ((J.restrictScalars ℝ) ∘ fun t => chartAction (c t) (v : H)) =
        fun t => canonicalL2RightAction ℚ G₀ hCST hG₀
          (D.unitaryArchimedeanAdelic C (c t)) (J (v : H)) := funext fun t => hj (c t) v
    rwa [hcurve] at hd

set_option hygiene false in
local notation "Jdef" => {i : E →+* ℝ // i ≠ C.distinguished}
set_option hygiene false in
local notation "Kc" => harrisFactorComplement n (I := E →+* ℝ) C.distinguished

variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ Gℝ W}
  {ξ : HarrisUnitaryLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ W}
  {κ : (E →+* ℝ) → Fin n → ℤ} {hξ : IsHarrisUnitaryDifferential ξK ξ}
  {μG : (E →+* ℝ) → Measure (ComplexGroup n)}
  {μU : Measure (noncompactInvolution n).unitary}
  {ν : Jdef → Measure (compactInvolution n).unitary}
  [BorelSpace (compactInvolution n).unitary] [MeasurableSpace Kc] [BorelSpace Kc]
  [∀ i, (ν i).IsHaarMeasure] [MeasurableSpace Gℝ] [BorelSpace Gℝ] [μU.IsHaarMeasure]

set_option maxHeartbeats 2500000 in
/-- A nonzero real-place test trace gives a cohomological Harish-Chandra module
inside the same adelic summand that contains the real Hilbert constituent. -/
theorem exists_harrisUnitaryArchimedeanCohomology_of_hasTrace (hn : 1 < n) (hdiv : D.IsDivision)
    (hτ : IsContinuousRepresentation τ) (hu : ∀ g x y, ⟪τ g x, τ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible τ) (hJ₀ : J ≠ 0) (hJT : ∀ v, J v ∈ T₀.toSubmodule)
    (tests : HarrisClozelArchimedeanTests κ hξ μG μU ν) (hirrξ : IsIrreducibleLieRepresentation ξ)
    {t : ℂ} (ht :
      let νc : Measure Kc := harrisCompactPlaceHaar (d := C.distinguished) ν
      HasTrace chartAction (harrisUnitaryProductHaar (d := C.distinguished) μU νc)
        (HarrisClozelArchimedeanTests.unitaryTest (n := n) (I := E →+* ℝ) (d := C.distinguished)
          (ξK := ξK) (ξ := ξ) tests) 1 t) (ht₀ : t ≠ 0) :
    ∃ π : HarrisUnitaryLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V,
      (harrisUnitaryPair n (E →+* ℝ) C.distinguished).IsGKModule ρ π ∧
      IsIrreducibleGKModule ρ π ∧
      D.IsUnitaryArchimedeanEmbedding C hCST hG₀ T₀ ρ π (J.toLinearMap.comp (V).subtype) ∧
      ∃ q ≤ 2 * (n - 1), Nontrivial (harrisUnitaryTensorCohomology ρ π ξK ξ q) := by
  obtain ⟨π, hGK, hI, hEmb, hd⟩ :=
    D.exists_harrisUnitaryArchimedeanEmbedding_of_intertwiner C τ T₀ J hJ hn hdiv hτ hu hirr
      hJ₀ hJT
  refine ⟨π, hGK, hI, hEmb, ?_⟩
  exact HarrisClozelArchimedeanTests.exists_nontrivial_cohomology_of_hasTrace
    (n := n) (I := E →+* ℝ) (d := C.distinguished) (σ := chartAction) tests hirrξ
    (D.harrisUnitaryArchimedeanAction_continuous C τ hτ) (fun g => hu ((e).symm g))
    (D.harrisUnitaryArchimedeanAction_irreducible C τ hirr) π hGK hd ht ht₀

end CentralSimpleUnitaryData

end Langlands.Shimura
