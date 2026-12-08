import Langlands.Shimura.PEL.HarrisFinitePartInfinitesimalCharacterProof
import Langlands.Shimura.PEL.HarrisGKReindexedSplitSpectrum
import Langlands.Shimura.PEL.HarrisPacketDecomposition
import Batteries.Tactic.OpenPrivate

/-! # Finite positive Witt coinvariants of the Harris compact-finite part -/

noncomputable section

open Algebra NumberField
open Langlands.Archimedean Langlands.FiniteVectors Langlands.Automorphic
open Langlands.Archimedean.HarishChandraPair
open Langlands.Algebra.RankOneMatrix Langlands.Algebra.UniversalEnveloping
open Langlands.Algebra.LieEnvelopingEquiv (center enveloping)
open UniversalEnvelopingAlgebra
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

open private carrier mem_carrier finite_mem_of_mem_closure closure_invariant_multiplierPositive
  closure_eq_top_of_invariant swapFinite swap_involutive swap_sq swap_image_stable
  from Langlands.Shimura.PEL.HarrisPacketDecomposition
open private chart_isGKModule chart_lift from Langlands.Shimura.PEL.HarrisGKReindexedSplitSpectrum
open private kAlgebra_mem_subrepresentation harrisWitt_decomposition harrisWitt_lie_mem_positive
  harrisWittCasimir_relation from Langlands.Shimura.Unitary.HarrisRankOneGeneration

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h j

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ

section Generation

variable (P : RealRepresentation.{u,v,w,h} D C)

local notation "V" => P.finitePart.toSubmodule

private theorem finitePart_eq_top_of_invariant_closure
    {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
    (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ) (S : Submodule ℂ V)
    (hS : PlaceComponent.IsStable P.compactAction P.lie S) (hne : S ≠ ⊥)
    (hinv : ∀ (g : G), ∀ x ∈ (carrier P S).topologicalClosure,
      P.action g x ∈ (carrier P S).topologicalClosure) : S = ⊤ := by
  have hc := closure_eq_top_of_invariant P S hne hinv
  apply top_unique
  intro x _
  refine finite_mem_of_mem_closure P hχ S hS x ?_
  rw [hc]
  exact Submodule.mem_top

private def HasFiniteGeneratingCompactSubrepresentation : Prop :=
  ∃ S : Subrepresentation P.compactAction, FiniteDimensional ℂ S.toSubmodule ∧
    ∀ T : Submodule ℂ V, S.toSubmodule ≤ T →
      (∀ X, ∀ x ∈ T, P.lie X x ∈ T) → T = ⊤

private theorem exists_finite_generating_compactSubrepresentation_rankTwo
    {D₂ : CentralSimpleUnitaryData E F A 2}
    {C₂ : HarrisSignatureCharts D₂.toSecondKindInvolution 2 Φ}
    (P₂ : RealRepresentation.{u,v,w,h} D₂ C₂)
    {χ : Subgroup.center (AlgebraInvolution.Points D₂.rationalInvolution ℝ) →* ℂˣ}
    (hχ : HasCentralCharacter D₂.rationalInvolution P₂.linearAction χ) (hU : P₂.IsUnitaryOnNormOne)
    (hone : ∀ τ : I, τ = C₂.distinguished) :
    HasFiniteGeneratingCompactSubrepresentation D₂ C₂ P₂ := by
  let V₂ := P₂.finitePart.toSubmodule
  let σ₂ := D₂.rationalInvolution
  let : Nontrivial V₂ := P₂.nontrivial_finitePart D₂ C₂ hU χ hχ
  obtain ⟨x, hx⟩ := exists_ne (0 : V₂)
  let Q := swapFinite P₂ hone
  let s := HarrisRankTwo.swapPoint D₂ C₂ hone
  let S := orbitSubrepresentation P₂.compactAction x
  let S' := orbitSubrepresentation P₂.compactAction (Q x)
  let : FiniteDimensional ℂ S.toSubmodule := P₂.isGKModule.1 x
  let : FiniteDimensional ℂ S'.toSubmodule := P₂.isGKModule.1 (Q x)
  have hxS : x ∈ S.toSubmodule := self_mem_orbitSpan _ x
  have hxS' : Q x ∈ S'.toSubmodule := self_mem_orbitSpan _ (Q x)
  refine ⟨S ⊔ S', ?_, fun T hST hTL => ?_⟩
  · rw [Subrepresentation.toSubmodule_sup]
    infer_instance
  rw [Subrepresentation.toSubmodule_sup] at hST
  have hxT : x ∈ T := hST (Submodule.mem_sup_left hxS)
  have hxT' : Q x ∈ T := hST (Submodule.mem_sup_right hxS')
  let B := T ⊓ T.map Q
  have hT : PlaceComponent.IsStable P₂.compactAction P₂.lie T :=
    ⟨group_stable_of_lie_stable (D₂.archimedeanPair_hasTangentOneParameterSubgroups C₂)
      P₂.isGKModule T hTL, hTL⟩
  have hT' := swap_image_stable P₂ hone T hT
  have hB : PlaceComponent.IsStable P₂.compactAction P₂.lie B :=
    ⟨fun k x hx => ⟨hT.1 k x hx.1, hT'.1 k x hx.2⟩,
      fun X x hx => ⟨hT.2 X x hx.1, hT'.2 X x hx.2⟩⟩
  have hxB : x ∈ B := ⟨hxT, ⟨Q x, hxT', swap_involutive P₂ hone x⟩⟩
  have hQB (y : V₂) (hy : y ∈ B) : Q y ∈ B := by
    refine ⟨?_, Submodule.mem_map_of_mem hy.1⟩
    obtain ⟨z, hz, he⟩ := (show y ∈ T.map Q from hy.2)
    rw [← he, show Q (Q z) = z from swap_involutive P₂ hone z]
    exact hz
  have hswap (y : P₂.Space) (hy : y ∈ (carrier P₂ B).topologicalClosure) :
      P₂.action s y ∈ (carrier P₂ B).topologicalClosure := by
    apply map_mem_closure (P₂.action s).continuous hy
    rintro _ ⟨z, hz, rfl⟩
    exact (mem_carrier P₂ B (Q z)).mpr (hQB z hz)
  have htop : B = ⊤ := by
    have hne : B ≠ ⊥ := fun he => hx ((Submodule.mem_bot ℂ).mp (he ▸ hxB))
    apply finitePart_eq_top_of_invariant_closure D₂ C₂ P₂ hχ B hB hne
    intro g y hy
    by_cases hg : 0 < (multiplier σ₂ g : ℝ)
    · exact closure_invariant_multiplierPositive P₂ hχ hU B hB g hg y hy
    · have hgs : 0 < (multiplier σ₂ (g * s) : ℝ) := by
        rw [map_mul, HarrisRankTwo.swapPoint_multiplier, Units.val_mul, Units.val_neg,
          Units.val_one, mul_neg_one]
        exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hg) (multiplier σ₂ g).ne_zero)
      have he : P₂.action (g * s) (P₂.action s y) = P₂.action g y := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_assoc, swap_sq hone, mul_one]
      rw [← he]
      exact closure_invariant_multiplierPositive P₂ hχ hU B hB _ hgs _ (hswap y hy)
  exact top_unique (htop ▸ (show B ≤ T from inf_le_left))

private theorem exists_finite_generating_compactSubrepresentation
    {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
    (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ) (hU : P.IsUnitaryOnNormOne) :
    HasFiniteGeneratingCompactSubrepresentation D C P := by
  by_cases hr : 3 ≤ n ∨ ∃ τ : I, τ ≠ d
  · let : Nontrivial V := P.nontrivial_finitePart D C hU χ hχ
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    let S := orbitSubrepresentation P.compactAction x
    refine ⟨S, P.isGKModule.1 x, fun T hST hTL => ?_⟩
    have hxT : x ∈ T := hST (self_mem_orbitSpan _ x)
    have hne : T ≠ ⊥ := fun he => hx ((Submodule.mem_bot ℂ).mp (he ▸ hxT))
    have hT : PlaceComponent.IsStable P.compactAction P.lie T :=
      ⟨group_stable_of_lie_stable (D.archimedeanPair_hasTangentOneParameterSubgroups C)
        P.isGKModule T hTL, hTL⟩
    exact finitePart_eq_top_of_invariant_closure D C P hχ T hT hne
      (fun g => closure_invariant_multiplierPositive P hχ hU T hT g
        (D.realMultiplier_positive C hr g))
  · have hn : n = 2 := by
      have hn' := D.rank_gt_one
      have hlt : ¬3 ≤ n := fun h => hr (Or.inl h)
      omega
    subst n
    exact exists_finite_generating_compactSubrepresentation_rankTwo P hχ hU
      (fun τ => not_not.mp (fun h => hr (Or.inr ⟨τ, h⟩)))

end Generation

section Coinvariants

variable {r : ℕ} (D₁ : CentralSimpleUnitaryData E F A (r + 2))
  (C₁ : HarrisSignatureCharts D₁.toSecondKindInvolution (r + 2) Φ)
  {J : Type j} [DecidableEq J] (e : (E →+* ℝ) ≃ J)

local notation "σ₁" => D₁.rationalInvolution
local notation "G₁" => AlgebraInvolution.Points σ₁ ℝ
local notation "d₁" => C₁.distinguished
local notation "𝔤" => D₁.complexLieAlgebra
local notation "𝔤I" => HarrisLieAlgebra (r + 2) I
local notation "eK" => D₁.archimedeanCentralizerChartEquiv C₁
local notation "e𝔤" => D₁.complexLieChartEquiv C₁

private local instance : Fintype I := Fintype.ofFinite I

/-- The compact-finite part of a representation unitary on the Harris norm-one
group with a central character has finite positive Witt coinvariants in the
reindexed real chart. -/
def HarrisFinitePartWittCoinvariantsStatement : Prop :=
  ∀ (P : RealRepresentation.{u,v,w,h} D₁ C₁) (χ : Subgroup.center G₁ →* ℂˣ),
    P.IsUnitaryOnNormOne → HasCentralCharacter σ₁ P.linearAction χ →
    let π := harrisReindexedLieAction D₁ C₁ e P.lie
    FiniteDimensional ℂ (P.finitePart.toSubmodule ⧸
      positiveCoinvariantSpan (π.comp (harrisWittLie (e d₁) r)))

set_option maxHeartbeats 1500000 in
theorem harrisFinitePartWittCoinvariants :
    HarrisFinitePartWittCoinvariantsStatement.{u,v,w,h,j} D₁ C₁ e := by
  intro P χ hU hχ
  let V := P.finitePart.toSubmodule
  let π := P.lie.comp (e𝔤).symm.toLieHom
  let ρ := P.compactAction.comp (eK).symm.toMonoidHom
  have hgk : (harrisPair (r + 2) I d₁).IsGKModule ρ π := chart_isGKModule P.isGKModule
  obtain ⟨S, hS, hgen⟩ := exists_finite_generating_compactSubrepresentation D₁ C₁ P hχ hU
  let S' : Subrepresentation ρ :=
    ⟨S.toSubmodule, fun k x hx => S.apply_mem_toSubmodule ((eK).symm k) hx⟩
  let : FiniteDimensional ℂ S'.toSubmodule := hS
  let cas := harrisWittCasimir d₁ r
  let z := center (enveloping (e𝔤).symm) cas
  obtain ⟨c, hc⟩ := harrisFinitePartInfinitesimalCharacter D₁ C₁ χ P hχ
    z.val z.property
  have hcas : lift ℂ π cas = c • 1 := by
    rw [show π = P.lie.comp (e𝔤).symm.toLieHom from rfl, chart_lift]
    simpa only [z, Langlands.Algebra.LieEnvelopingEquiv.center_apply, envelopingAction,
      Algebra.algebraMap_eq_smul_one] using hc
  let N := harrisWittPositive d₁ r
  have hfin : letI := representationModule (π.comp N.incl)
      Module.Finite (UniversalEnvelopingAlgebra ℂ N) V := by
    refine moduleFinite_of_rankOne_decomposition _ _ π _ S'.toSubmodule
      (fun X y hy => kAlgebra_mem_subrepresentation d₁ r hgk S' X y hy) ?_
      (harrisWitt_decomposition d₁ r) (harrisWitt_lie_mem_positive d₁ r)
      cas (1 / 2) c (by norm_num) (harrisWittCasimir_relation d₁ r) hcas
    intro T hST hT
    refine hgen T hST fun X x hx => ?_
    simpa [π] using hT (e𝔤 X) x hx
  have hwitt : (harrisReindexedLieAction D₁ C₁ e P.lie).comp (harrisWittLie (e d₁) r) =
      π.comp (harrisWittLie d₁ r) := by
    exact LieHom.ext fun X => congrArg π (harrisLieReindex_symm_witt e d₁ X)
  dsimp only
  rw [hwitt, positiveCoinvariantSpan_harrisWittLie]
  exact finite_lieCoinvariants (π.comp N.incl) hfin

end Coinvariants

end Langlands.Shimura.KottwitzReal
