import Langlands.Analysis.Meromorphic.IdentityTheorem
import Langlands.Covering.KazhdanPatterson.KPCoverBorelAutomorphy
import Langlands.Covering.KazhdanPatterson.KPCoverBorelSeriesLinearity

/-! # Holomorphy domains for KP Borel continuations -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Filter MeasureTheory NumberField Set Topology
open Langlands.Analysis.Meromorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear
open Langlands.Global Langlands.GroupScheme
open Langlands.NormalizedTwoCocycle.Extension (projection)
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

section Uniqueness

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  {p : E →* AdelicGL K r} {f : E → ℂ}
  {E₁ E₂ : (Fin r → ℂ) → E → ℂ} {D₁ D₂ : Set (Fin r → ℂ)}

/-- Two continuations of the same flat Eisenstein family agree on their common holomorphy
domain. -/
theorem IsKPEisensteinContinuation.eqOn {Eis : (E → ℂ) → E → ℂ}
    (h₁ : IsKPEisensteinContinuation p Eis f E₁)
    (h₂ : IsKPEisensteinContinuation p Eis f E₂)
    (hm₁ : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => E₁ ν g) D₁)
    (hm₂ : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => E₂ ν g) D₂) :
    EqOn E₁ E₂ (D₁ ∩ D₂) := by
  obtain ⟨R₁, h₁⟩ := h₁
  obtain ⟨R₂, h₂⟩ := h₂
  intro ν hν
  funext g
  refine (hm₁ g).eq_of_eqOn_isOpen (hm₂ g)
    (isOpen_setOf_isKPRegularParameter (r := r) (max R₁ R₂))
    (nonempty_setOf_isKPRegularParameter r (max R₁ R₂)) ?_ ν hν.1 hν.2
  intro s hs _ _
  have hs₁ : IsKPRegularParameter R₁ s := fun i j hij =>
    (le_max_left R₁ R₂).trans_lt (hs i j hij)
  have hs₂ : IsKPRegularParameter R₂ s := fun i j hij =>
    (le_max_right R₁ R₂).trans_lt (hs i j hij)
  have hF := isFlatBorelFamily_flatBorelFamily p f
  exact congrFun ((h₁ s hs₁ _ hF).trans (h₂ s hs₂ _ hF).symm) g

/-- Two continuations of the same normalized intertwining family agree on their common
holomorphy domain. -/
theorem IsKPIntertwiningContinuation.eqOn {I : (E → ℂ) → E → ℂ} {s : Equiv.Perm (Fin r)}
    (h₁ : IsKPIntertwiningContinuation p I s f E₁)
    (h₂ : IsKPIntertwiningContinuation p I s f E₂)
    (hm₁ : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => E₁ ν g) D₁)
    (hm₂ : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => E₂ ν g) D₂) :
    EqOn E₁ E₂ (D₁ ∩ D₂) := by
  obtain ⟨R₁, h₁⟩ := h₁
  obtain ⟨R₂, h₂⟩ := h₂
  intro ν hν
  funext g
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  refine (hm₁ g).eq_of_eqOn_isOpen (hm₂ g)
    (isOpen_setOf_isKPRegularParameter (r := r) (max R₁ R₂))
    (nonempty_setOf_isKPRegularParameter r (max R₁ R₂)) ?_ ν hν.1 hν.2
  intro z hz _ _
  have hz₁ : IsKPRegularParameter R₁ z := fun i j hij =>
    (le_max_left R₁ R₂).trans_lt (hz i j hij)
  have hz₂ : IsKPRegularParameter R₂ z := fun i j hij =>
    (le_max_right R₁ R₂).trans_lt (hz i j hij)
  have hF := isFlatBorelFamily_flatBorelFamily p f
  apply mul_left_cancel₀ (a := borelHeightCharacter (kpWeylParameter s z) t)
  · rw [borelHeightCharacter_eq_exp_sum]
    exact Complex.exp_ne_zero _
  · exact (h₁ z hz₁ _ hF g t ht).symm.trans (h₂ z hz₂ _ hF g t ht)

omit [Group E] in
/-- A zero family on its holomorphy domain has the root-hyperplane bound with no factors. -/
theorem isKPRootHyperplaneBounded_of_eqOn_zero
    (h : EqOn E₁ (fun _ => 0) D₁) : IsKPRootHyperplaneBounded E₁ D₁ := by
  intro ν₀
  refine ⟨∅, 0, univ, by simp, isOpen_univ, mem_univ ν₀, fun g => ?_⟩
  exact ⟨fun _ => 0, differentiableOn_const 0, fun ν _ hν => by rw [h hν]; simp⟩

end Uniqueness

section Frechet

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] {N d : ℕ}
  (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N))
  (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)
  (π : E →* AdelicGroupPoints K (kpLinearScheme K r))
  (σ : AdelicGroupPoints.rationalSubgroup K (kpLinearScheme K r) →* E)

/-- The value condition in the Fréchet continuation of a smooth KP Eisenstein family. -/
def IsKPSmoothAutomorphicValue (φ : E → ℂ) : Prop :=
  IsSmoothFunction π φ ∧ Covering.CentralCover.IsCenterFinite hsmooth hcalc π φ ∧
    Covering.CentralCover.HasModerateGrowth rho π φ

/-- A Fréchet-valued continuation represents the same scalar family on any open dense set
on which their evaluations agree. Intersect each local holomorphy domain with that set. -/
theorem IsKPFrechetMeromorphic.congrOn
    {E₁ E₂ : (Fin r → ℂ) → E → ℂ} {D : Set (Fin r → ℂ)} {P : (E → ℂ) → Prop}
    (h : IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc π σ E₁ P)
    (hDo : IsOpen D) (hDd : Dense D) (heq : EqOn E₁ E₂ D) :
    IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc π σ E₂ P := by
  intro ν₀
  obtain ⟨W, hν₀, R, L, hL, F', DW, hm, hv⟩ := h ν₀
  let D' := DW ∩ (Subtype.val : W → (Fin r → ℂ)) ⁻¹' D
  have ho : IsOpen D' := hm.1.inter (hDo.preimage continuous_subtype_val)
  have hd : Dense D' :=
    hm.2.1.inter_of_isOpen_left (hDd.preimage W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap)
      hm.1
  refine ⟨W, hν₀, R, L, hL, F', D', ?_, fun ν hν => ?_⟩
  · obtain ⟨_, _, hhol, hloc⟩ := hm
    refine ⟨ho, hd, fun ell => (hhol ell).mono inter_subset_left, fun s₀ => ?_⟩
    obtain ⟨V, hVo, hVc, hs₀, g, k, hg, hg₀, hk, hgk⟩ := hloc s₀
    exact ⟨V, hVo, hVc, hs₀, g, k, hg, hg₀, hk, fun s hs => hgk s ⟨hs.1.1, hs.2⟩⟩
  · rw [← heq hν.2]
    exact hv ν hν.1

variable [IsTopologicalGroup E]

/-- The zero function has the smooth automorphic value condition. -/
theorem isKPSmoothAutomorphicValue_zero
    (hp : IsOpenMap (generalLinearMatrixProjection π)) :
    IsKPSmoothAutomorphicValue rho hsmooth hcalc π (0 : E → ℂ) := by
  refine ⟨isSmoothFunction_of_generalLinear π continuous_const
      isArchimedeanSmooth_zero hasFiniteLevel_zero,
    isCenterFinite_of_generalLinear π hsmooth hcalc hp
      isArchimedeanSmooth_zero (isCenterFinite_zero hp),
    ⟨1, zero_lt_one, 0, fun g => by simp⟩⟩

/-- A constant zero family has a Fréchet realization with growth exponent zero and full
finite-adelic invariance. -/
theorem isKPFrechetMeromorphic_zero
    (hp : IsOpenMap (generalLinearMatrixProjection π)) :
    IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc π σ (fun _ => 0)
      (IsKPSmoothAutomorphicValue rho hsmooth hcalc π) := by
  intro ν₀
  let W : TopologicalSpace.Opens (Fin r → ℂ) := ⊤
  let L := ((AdelicGroupPoints.infinite K (kpLinearScheme K r)).toMonoidHom.comp π).ker
  have hL : IsFiniteLevelSubgroup π L :=
    ⟨fun y hy => hy, ⟨univ, univ_mem, fun y _ hy => hy⟩⟩
  let F' : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho 0 L := fun _ => 0
  have : ConnectedSpace W :=
    isConnected_iff_connectedSpace.mp (isConnected_univ : IsConnected (univ : Set (Fin r → ℂ)))
  refine ⟨W, mem_univ ν₀, 0, L, hL, F', univ, ?_,
    fun _ _ => ⟨rfl, isKPSmoothAutomorphicValue_zero rho hsmooth hcalc π hp⟩⟩
  have hh : IsHolomorphicOn 𝓘(ℂ, Fin r → ℂ) F' univ := by
    intro ell
    exact mdifferentiableOn_const (I := 𝓘(ℂ, Fin r → ℂ)) (I' := 𝓘(ℂ, ℂ))
      (c := ell (F' ⟨ν₀, mem_univ ν₀⟩))
  exact ⟨isOpen_univ, dense_univ, hh, fun s =>
    ⟨univ, isOpen_univ, isConnected_univ, mem_univ s, fun _ => 1, F',
      mdifferentiableOn_const, ⟨s, mem_univ s, one_ne_zero⟩, hh, fun t _ => one_smul _ _⟩⟩

end Frechet

section Zero

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)

/-- The zero family continues the Eisenstein series of the zero section. -/
theorem isKPEisensteinContinuation_zero :
    IsKPEisensteinContinuation (kpNumberFieldAdelicProjection D) (kpEisensteinSeries D σ) 0
      (fun _ => 0) := by
  refine ⟨0, fun ν _ F hF => ?_⟩
  rw [hF.eq_flatBorelFamily]
  funext g
  simp [kpEisensteinSeries, genuineEisensteinSeries, flatBorelFamily]

variable {E : Type v} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- The zero family continues the normalized intertwining integral of the zero section. -/
theorem isKPIntertwiningContinuation_zero (U : UnipotentLiftFamily p s)
    (haar : @Measure (Adeles K) (borel (Adeles K))) (w : Equiv.Perm (Fin r)) :
    IsKPIntertwiningContinuation p (borelIntertwiningIntegral U haar w) w 0 (fun _ => 0) := by
  refine ⟨0, fun ν _ F hF g t _ => ?_⟩
  rw [hF.eq_flatBorelFamily]
  simp [borelIntertwiningIntegral, borelIntertwiningIntegrand, flatBorelFamily]

end Zero

end Langlands.KazhdanPatterson
