import Langlands.Shimura.PEL.HarrisPacketSummandRealization
import Langlands.Shimura.PEL.HarrisPacketCohomologyReduction
import Langlands.Shimura.PEL.HarrisGKSubmoduleProof
import Langlands.Representation.Archimedean.HilbertSubmoduleAction
import Langlands.Representation.Archimedean.GKHilbertIrreducibility

/-! # The multiplier-one realization of a Harris summand -/

noncomputable section

open Algebra NumberField MeasureTheory Set Topology
open scoped Classical ENNReal InnerProductSpace TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair Langlands.FiniteVectors

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "H" => (multiplier σ).ker
local notation "K∞" => D.archimedeanCentralizer C
local notation "K₀" => harrisCompactFactor D C
local notation "𝔤" => D.complexLieAlgebra
local notation "𝔤₀" => D.realLieAlgebra

variable (D) in
/-- The multiplier-one subgroup includes into the norm-one section. -/
def harrisMultiplierOneInclusion : H →* G₁ :=
  Subgroup.inclusion fun g hg => by
    change (multiplier σ g) ^ 2 = 1
    rw [show multiplier σ g = 1 from hg, one_pow]

omit [IsScalarTower E F A] in
variable (D) in
/-- The multiplier-one subgroup is open inside the norm-one section. -/
theorem isOpenEmbedding_harrisMultiplierOneInclusion :
    IsOpenEmbedding (harrisMultiplierOneInclusion D) := by
  let : Module.Finite ℚ A := D.finite_rat
  have hrange : range (harrisMultiplierOneInclusion D) =
      {g : G₁ | 0 < (multiplier σ g.val : ℝ)} := by
    ext g
    constructor
    · rintro ⟨z, rfl⟩
      change 0 < (multiplier σ z.val : ℝ)
      rw [show multiplier σ z.val = 1 from z.prop, Units.val_one]
      exact zero_lt_one
    · intro hg
      have hsq : (multiplier σ g.val : ℝ) ^ 2 = 1 := by
        have he : (multiplier σ g.val) ^ 2 = 1 := g.prop
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
          congrArg (fun r : ℝˣ => (r : ℝ)) he
      have hν : multiplier σ g.val = 1 := by
        apply Units.ext
        change 0 < (multiplier σ g.val : ℝ) at hg
        rcases sq_eq_one_iff.mp hsq with h | h
        · exact h
        · linarith
      exact ⟨⟨g.val, hν⟩, Subtype.ext rfl⟩
  have hle : (multiplier σ).ker ≤ normOne σ :=
    fun g hg => (harrisMultiplierOneInclusion D ⟨g, hg⟩).prop
  refine ⟨IsEmbedding.inclusion hle, ?_⟩
  rw [hrange]
  exact isOpen_lt continuous_const
    (Units.continuous_val.comp ((AlgebraInvolution.Points.continuous_multiplier σ ℝ).comp
      continuous_subtype_val))

local instance : MeasurableSpace (multiplier D.rationalInvolution).ker := borel _
local instance : BorelSpace (multiplier D.rationalInvolution).ker := ⟨rfl⟩

omit [IsScalarTower E F A] in
variable (D) in
/-- The pullback of a Haar measure on the norm-one section is Haar on the
multiplier-one subgroup. -/
theorem isHaarMeasure_comap_harrisMultiplierOneInclusion (μ : Measure G₁) [μ.IsHaarMeasure] :
    (μ.comap (harrisMultiplierOneInclusion D)).IsHaarMeasure := by
  let : Module.Finite ℚ A := D.finite_rat
  exact Measure.IsHaarMeasure.comap (mH := inferInstance) μ
    (isOpenEmbedding_harrisMultiplierOneInclusion D)

variable (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsUnitaryOnNormOne)
  {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
  (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ)
  (S : Submodule ℂ P.finitePart.toSubmodule)
  (hK : ∀ k : D.archimedeanCentralizer C, ∀ x ∈ S, P.compactAction k x ∈ S)
  (hL : ∀ X : D.complexLieAlgebra, ∀ x ∈ S, P.lie X x ∈ S)

local notation "W" => harrisSummandClosure P S

/-- The multiplier-one action on the Hilbert closure of a stable compact-finite subspace. -/
def harrisSummandAction : H →* (W →L[ℂ] W) :=
  invariantSubmoduleRepresentation (P.action.comp (H).subtype) W fun g x => by
    let : CompleteSpace W :=
      (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
    have h := (harrisSummandClosure_projection P hP hχ S hK hL).2 g.val g.prop (x : P.Space)
    rw [Submodule.starProjection_eq_self_iff.mpr x.prop] at h
    exact Submodule.starProjection_eq_self_iff.mp h

local notation "R" => harrisSummandAction P hP hχ S hK hL

@[simp]
theorem coe_harrisSummandAction (g : H) (x : W) :
    (R g x : P.Space) = P.action g.val x := rfl

theorem isContinuousRepresentation_harrisSummandAction :
    IsContinuousRepresentation R := by
  have hcont : Continuous fun p : G × P.Space => P.action p.1 p.2 := P.continuous_action
  exact isContinuousRepresentation_invariantSubmodule _ _ _
    (hcont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))

theorem inner_harrisSummandAction (g : H) (x y : W) :
    ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  hP (harrisMultiplierOneInclusion D g) x y

/-- The compact factor acts on the closure through the multiplier-one subgroup. -/
abbrev harrisSummandCompactAction : Representation ℂ K₀ W :=
  ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
    ((R).comp (Subgroup.inclusion inf_le_right))

local notation "ρW" => harrisSummandCompactAction P hP hχ S hK hL

/-- The compact-finite vectors in the restricted action are represented by the subspace
from which the Hilbert closure was formed. -/
theorem isFiniteVector_harrisSummandAction_iff (x : W) :
    IsFiniteVector ρW x ↔
      ∃ s ∈ S, (s : P.Space) = (x : P.Space) := by
  let ρP := normCompactRepresentation K₀ P.action
  let j : Representation.IntertwiningMap ρW ρP :=
    ⟨(W).subtype, fun k => LinearMap.ext fun v => rfl⟩
  have hj : Function.Injective j := Subtype.val_injective
  rw [← isFiniteVector_map_iff j hj x]
  change IsFiniteVector ρP (x : P.Space) ↔ _
  rw [isFiniteVector_harrisCompactFactor_iff P hχ]
  constructor
  · intro hx
    let s : P.finitePart.toSubmodule := ⟨x, hx⟩
    exact ⟨s, ((harrisSummandClosure_projection P hP hχ S hK hL).1 s).mp x.prop, rfl⟩
  · rintro ⟨s, _, hs⟩
    rw [← hs]
    exact s.prop

/-- Integrability of compact-finite matrix coefficients passes to the multiplier-one
action on the Hilbert closure. -/
theorem memLp_harrisSummandAction {μ : Measure G₁} {p : ℝ≥0∞}
    (hμ : P.HasLpCoefficients μ p) (x y : W)
    (hx : IsFiniteVector ρW x) (hy : IsFiniteVector ρW y) :
    MemLp (fun g : H => ⟪x, R g y⟫_ℂ) p (μ.comap (harrisMultiplierOneInclusion D)) := by
  obtain ⟨s, _, hs⟩ := (isFiniteVector_harrisSummandAction_iff P hP hχ S hK hL x).mp hx
  obtain ⟨t, _, ht⟩ := (isFiniteVector_harrisSummandAction_iff P hP hχ S hK hL y).mp hy
  let i := harrisMultiplierOneInclusion D
  have hi : MeasurableEmbedding i :=
    (isOpenEmbedding_harrisMultiplierOneInclusion D).measurableEmbedding
  have h : MemLp (fun g : G₁ => ⟪(s : P.Space), P.action g (t : P.Space)⟫_ℂ) p
      ((μ.comap i).map i) := by
    rw [hi.map_comap]
    exact (hμ s t).mono_measure Measure.restrict_le_self
  change MemLp (fun g : H => ⟪(x : P.Space), P.action g.val (y : P.Space)⟫_ℂ) p (μ.comap i)
  rw [← hs, ← ht]
  exact hi.memLp_map_measure_iff.mp h

/-- An irreducible stable compact-finite subspace realizes a topologically irreducible
unitary representation on the multiplier-one subgroup. -/
theorem isTopologicallyIrreducible_harrisSummandAction
    (hirr : IsIrreducibleGKModule (restrictCompactAction P.compactAction S hK)
      (restrictLieAction P.lie S hL)) : IsTopologicallyIrreducible R := by
  let : Module.Finite ℚ A := D.finite_rat
  let : Nontrivial S := hirr.1
  let j : S →ₗ[ℂ] P.Space := P.finitePart.toSubmodule.subtype.comp S.subtype
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  let jW : S →ₗ[ℂ] W := j.codRestrict W fun s =>
    (S.map P.finitePart.toSubmodule.subtype).le_topologicalClosure ⟨s.val, s.prop, rfl⟩
  have hjW : Function.Injective jW :=
    fun _ _ he => hj (congrArg (fun y : W => (y : P.Space)) he)
  refine ⟨hjW.nontrivial, fun U hU hUstable => ?_⟩
  let M := U.map (W).subtype
  have hM : IsClosed (M : Set P.Space) :=
    (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure
      |>.isClosedEmbedding_subtypeVal.isClosedMap _ hU
  let : CompleteSpace M := hM.completeSpace_coe
  let B := M.starProjection
  have hMle : M ≤ W := by
    rintro _ ⟨x, _, rfl⟩
    exact x.prop
  have hMstable (g : H) (x : P.Space) (hx : x ∈ M) : P.action g.val x ∈ M := by
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨R g v, hUstable g v hv, rfl⟩
  have hMnormalized (g : G) (hg : (normalized σ g).val ∈ H) (x : P.Space) (hx : x ∈ M) :
      P.action g x ∈ M := by
    let z := scalarCentral σ (scale σ g)
    have he : P.action g x = (χ z : ℂ) • P.action (normalized σ g).val x := by
      calc
        P.action g x = P.action (z.val * (normalized σ g).val) x :=
          congrArg (fun g : G => P.action g x) (scalarPoint_mul_normalized σ g).symm
        _ = _ := by
          rw [map_mul, mul_apply_eq_comp]
          exact hχ z _
    rw [he]
    exact M.smul_mem _ (hMstable ⟨(normalized σ g).val, hg⟩ x hx)
  let N := M.comap j
  let κ := restrictCompactAction P.compactAction S hK
  let d := restrictLieAction P.lie S hL
  have hNK (k : K∞) (x : S) (hx : x ∈ N) : κ k x ∈ N :=
    hMnormalized k.val (normalized_mem_harrisCompactFactor D C k).2 (j x) hx
  have hND₀ (X : 𝔤₀) (x : S) (hx : x ∈ N) : j (d ((1 : ℂ) ⊗ₜ[ℝ] X) x) ∈ M := by
    let γ (t : ℝ) := D.pointsExp C (t • X)
    let i := harrisMultiplierOneInclusion D
    have hγ : Continuous (normalized σ ∘ γ) :=
      (continuous_normalized σ).comp (continuous_pointsExp_smul D C X)
    have hγ₀ : normalized σ (γ 0) = 1 := by
      simp only [γ, zero_smul, D.pointsExp_zero]
      simpa using normalized_scalarPoint_mul_normOne σ 1 1
    have hopen := (isOpenEmbedding_harrisMultiplierOneInclusion D).isOpen_range.preimage hγ
    have hmem : (0 : ℝ) ∈ (normalized σ ∘ γ) ⁻¹' range i := by
      exact ⟨1, (map_one i).trans hγ₀.symm⟩
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, P.action (γ t) (j x) ∈ M := by
      filter_upwards [hopen.mem_nhds hmem] with t ht
      obtain ⟨g, hg⟩ := ht
      refine hMnormalized (γ t) ?_ (j x) hx
      have he : g.val = (normalized σ (γ t)).val := congrArg Subtype.val hg
      rw [← he]
      exact g.prop
    have hd : HasDerivAt (fun t : ℝ => P.action (γ t) (j x))
        (j (d ((1 : ℂ) ⊗ₜ[ℝ] X) x)) 0 := P.differentiates X x.val
    have hBd := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
    have he : (fun t : ℝ => P.action (γ t) (j x)) =ᶠ[𝓝 0]
        (fun t : ℝ => B (P.action (γ t) (j x))) := by
      filter_upwards [hnear] with t ht
      exact (Submodule.starProjection_eq_self_iff.mpr ht).symm
    exact Submodule.starProjection_eq_self_iff.mp ((hBd.congr_of_eventuallyEq he).unique hd)
  have hND (X : 𝔤) (x : S) (hx : x ∈ N) : d X x ∈ N := by
    change X ∈ M.comap (j.comp (LinearMap.applyₗ x ∘ₗ d.toLinearMap))
    have hspan := span_one_tmul_eq_top D
    apply (show Submodule.span ℂ (range fun X : 𝔤₀ => (1 : ℂ) ⊗ₜ[ℝ] X) ≤ _ from
      Submodule.span_le.mpr (by rintro _ ⟨Y, rfl⟩; exact hND₀ Y x hx))
    rw [hspan]
    exact Submodule.mem_top
  rcases hirr.2 N hNK hND with hN | hN
  · left
    let ρ := normCompactRepresentation K₀ P.action
    let T : ρ.IntertwiningMap ρ :=
      B.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun k x =>
        starProjection_commutes_of_invariant (P.action.comp (H).subtype) M hM hMstable
          (fun g y z => hP (harrisMultiplierOneInclusion D g) y z) ⟨k.val, k.prop.2⟩ x
    have hzero (s : S) : B (j s) = 0 := by
      have hfin := ((isFiniteVector_harrisCompactFactor_iff P hχ (j s)).mpr s.val.prop).map T
      let y : P.finitePart.toSubmodule := ⟨B (j s),
        (isFiniteVector_harrisCompactFactor_iff P hχ _).mp hfin⟩
      have hyM : (y : P.Space) ∈ M := M.starProjection_apply_mem _
      let t : S := ⟨y, ((harrisSummandClosure_projection P hP hχ S hK hL).1 y).mp
        (hMle hyM)⟩
      have ht : t ∈ N := hyM
      rw [hN, Submodule.mem_bot] at ht
      change j t = 0
      rw [ht, map_zero]
    have hclosed : IsClosed {x : P.Space | B x = 0} :=
      isClosed_eq B.continuous continuous_const
    have hkill : (W : Set P.Space) ⊆ {x | B x = 0} :=
      closure_minimal (by rintro _ ⟨s, hs, rfl⟩; exact hzero ⟨s, hs⟩) hclosed
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxM : (x : P.Space) ∈ M := ⟨x, hx, rfl⟩
    exact Subtype.ext ((Submodule.starProjection_eq_self_iff.mpr hxM).symm.trans (hkill x.prop))
  · right
    have hWM : W ≤ M := closure_minimal (by
      rintro _ ⟨s, hs, rfl⟩
      have h : (⟨s, hs⟩ : S) ∈ N := by rw [hN]; exact Submodule.mem_top
      exact h) hM
    rw [Submodule.eq_top_iff']
    intro x
    obtain ⟨y, hy, he⟩ := hWM x.prop
    exact (show y = x from Subtype.ext he) ▸ hy

end Langlands.Shimura.KottwitzReal
