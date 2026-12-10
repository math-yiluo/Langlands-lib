import Langlands.Representation.RealReductive.Character
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.InducedCharacterFullLeviEvaluation
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.ReductiveRealizationEquiv
import Langlands.Representation.RealReductive.ZeroReductiveInnerType
import Langlands.Representation.RealReductive.ZeroGroupTestFunction

/-! # The trace of induction from the full Levi on the zero group -/

noncomputable section

open Function MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped ContDiff ENNReal Manifold Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A regular character function represents the trace for every choice of Haar measure. -/
theorem IsRegularCharacterFunction.of_isHaarMeasure
    (π : HilbertRepresentation.{v, w} G) {χ : R.splitComponent →* ℂˣ}
    {μ μ' : Measure R.zeroGroup} [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction π χ μ Θ) :
    IsRegularCharacterFunction π χ μ' Θ := by
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let r := Measure.haarScalarFactor μ' μ
  have hμ : μ' = (r : ℝ≥0∞) • μ := Measure.isMulLeftInvariant_eq_smul μ' μ
  refine ⟨hΘ.1, fun f hf => ?_, fun f hf => ?_⟩
  · rw [hμ]
    exact (hΘ.2.1 f hf).smul_measure_nnreal
  · obtain ⟨T, hT, htr, hI⟩ := hΘ.2.2 f hf
    let c : ℂ := ((r : ℝ) : ℂ)
    rw [hμ]
    refine ⟨c • T, isTraceClass_smul _ _ hT, ?_, fun x => ⟨?_, ?_⟩⟩
    · rw [operatorTrace_smul _ _ hT, htr, integral_smul_measure, ENNReal.coe_toReal]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (r : ℝ) _).symm
    · exact (hI x).1.smul_measure_nnreal
    · rw [_root_.smul_apply, (hI x).2, integral_smul_measure, ENNReal.coe_toReal]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (r : ℝ) _).symm

namespace ParabolicPair

variable (P : ParabolicPair R) (hP : P.leviSubgroup = ⊤)

/-- The equivalence from the ambient zero group to the slice of the full zero Levi. -/
def fullLeviSliceEquiv : R.zeroGroup ≃ₜ* P.zeroLevi.zeroGroup :=
  (P.fullLeviZeroGroupEquiv hP).trans P.zeroLeviZeroGroupEquiv.symm

@[simp] theorem fullLeviSliceEquiv_coe (g : R.zeroGroup) :
    ((P.fullLeviSliceEquiv hP g : P.zeroLevi.zeroGroup) : P.zeroLeviSubgroup) =
      P.fullLeviZeroGroupEquiv hP g := rfl

include hP

/-- For the full Levi the discriminant of the Levi realization is the ambient discriminant. -/
theorem fullLevi_weylDiscriminant (z : P.leviSubgroup) :
    P.leviGroup.weylDiscriminant z = R.weylDiscriminant (z : G) :=
  (P.leviGroup.weylDiscriminant_toUnitsEquiv R (P.fullLeviEquiv hP) (fun _ => rfl) z).symm

/-- The Weyl discriminant of the full zero Levi is the ambient discriminant on the zero group. -/
theorem fullLevi_zeroLevi_weylDiscriminant (hR : R.IsInnerType) (g : R.zeroGroup) :
    P.zeroLevi.weylDiscriminant (P.fullLeviZeroGroupEquiv hP g) = R.weylDiscriminant (g : G) := by
  rw [← R.weylDiscriminant_zeroReductive hR g]
  exact (R.zeroReductive hR).weylDiscriminant_toUnitsEquiv P.zeroLevi
    (P.fullLeviZeroGroupEquiv hP) (fun _ => rfl) g

/-- The full zero Levi has trivial split Lie component, as does the ambient zero group. -/
theorem fullLevi_zeroLevi_lieSplitComponent (hR : R.IsInnerType) :
    P.zeroLevi.lieSplitComponent = ⊥ := by
  let S := R.zeroReductive hR
  let e := (P.fullLeviZeroGroupEquiv hP).symm
  have he : ∀ m, S.toUnits (e m) = P.zeroLevi.toUnits m := fun _ => rfl
  let L := P.zeroLevi.lieEquivOfToUnitsEquiv S e he
  rw [eq_bot_iff]
  intro X hX
  have hL : ∀ Y : P.zeroLevi.lieAlgebra, (L Y : 𝔸) = Y := fun _ => rfl
  have hmem : L X ∈ S.lieSplitComponent := by
    rw [P.zeroLevi.mem_lieSplitComponent_iff_commute] at hX
    rw [S.mem_lieSplitComponent_iff_commute]
    constructor
    · change R.dagger (L X : 𝔸) = (L X : 𝔸)
      rw [hL]
      exact hX.1
    · intro Y
      obtain ⟨Z, rfl⟩ := L.surjective Y
      simpa only [hL] using hX.2 Z
  have hzero : L X = 0 := S.eq_zero_of_mem_lieSplitComponent_of_exp_mem
    (R.zeroReductive_isInnerType hR) hmem
    (R.zeroGroup_zeroReductive hR ▸ Subgroup.mem_top _)
  exact (Submodule.mem_bot ℝ).mpr (L.map_eq_zero_iff.mp hzero)

/-- A test on the ambient zero group transfers to the test space of the full zero Levi. -/
theorem fullLevi_mem_testFunction (hR : R.IsInnerType)
    {χM : P.zeroLevi.splitComponent →* ℂˣ} {f : R.zeroGroup → ℂ}
    (hf : f ∈ GlobalTestFunction (R.zeroReductive hR)) :
    f ∘ (P.fullLeviZeroGroupEquiv hP).symm ∈ TestFunction P.zeroLevi χM := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := P.zeroLevi.expChartedSpace
  let := (R.zeroReductive hR).expChartedSpace
  apply (P.zeroLevi.mem_testFunction_of_fullSlice P.zeroLevi_zeroGroup_eq_top
    (P.fullLevi_zeroLevi_lieSplitComponent hP hR)).mpr
  have he := P.zeroLevi.contMDiff_toUnitsEquiv (R.zeroReductive hR)
    (P.fullLeviZeroGroupEquiv hP).symm (fun _ => rfl)
  exact ⟨hf.1.comp he, hf.2.comp_homeomorph (P.fullLeviZeroGroupEquiv hP).symm.toHomeomorph⟩

/-- When the Levi is full, the normalized induced trace on the zero group is represented by
the transported inducing character. -/
theorem hasTraceOn_fullLevi (hR : R.IsInnerType)
    (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual) (hδ : δ.IsUnitary)
    {μM : Measure P.zeroLevi.zeroGroup} [μM.IsHaarMeasure]
    {χM : P.zeroLevi.splitComponent →* ℂˣ} {Θδ : P.zeroLevi.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χM μM Θδ)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
    {f : G → ℂ} (hf : f ∈ TestFunction R χ) :
    Integrable (fun g : R.zeroGroup => f (g : G) * Θδ (P.fullLeviSliceEquiv hP g)) μ ∧
      HasTraceOn (P.normalizedInduction δ ν).action R.zeroGroup μ f
        (∫ g : R.zeroGroup, f (g : G) * Θδ (P.fullLeviSliceEquiv hP g) ∂μ) := by
  let e := P.fullLeviSliceEquiv hP
  let b := P.fullLeviZeroGroupEquiv hP
  let em := e.toHomeomorph.toMeasurableEquiv
  let μ' := μ.map e
  have : μ'.IsHaarMeasure := e.isHaarMeasure_map μ
  have hΘ' := hΘ.of_isHaarMeasure (μ' := μ') δ
  let fM : P.zeroLeviSubgroup → ℂ := fun m => f (b.symm m : G)
  have hfR : (fun g : R.zeroGroup => f (g : G)) ∈ GlobalTestFunction (R.zeroReductive hR) :=
    ⟨(R.restrict_mem_testFunction hR χ hf).1, hf.2.1⟩
  have hfM : fM ∈ TestFunction P.zeroLevi χM :=
    P.fullLevi_mem_testFunction hP hR hfR
  have hfem (g : R.zeroGroup) : fM ((em g : P.zeroLevi.zeroGroup) : P.zeroLeviSubgroup) = f g := by
    change f (b.symm (b g) : G) = f g
    rw [b.symm_apply_apply]
  have hscalar : (fun m : P.zeroLevi.zeroGroup => fM m * Θδ m) ∘ em =
      fun g : R.zeroGroup => f (g : G) * Θδ (e g) := by
    funext g
    change fM (em g : P.zeroLevi.zeroGroup) * Θδ (e g) = f (g : G) * Θδ (e g)
    rw [hfem]
  refine ⟨hscalar ▸ (integrable_map_equiv em _).mp (hΘ'.2.1 fM hfM), ?_⟩
  change HasTraceOn (P.normalizedInductionRep δ ν) R.zeroGroup μ f _
  obtain ⟨T, hT, ht, hI⟩ := hΘ'.2.2 fM hfM
  let E := (P.fullLeviInductionEquiv δ ν hP hδ).symm
  refine ⟨isometryConj E.symm T, isTraceClass_isometryConj E.symm T hT, ?_, fun x => ?_⟩
  · rw [operatorTrace_isometryConj _ _ hT, ht]
    exact hscalar ▸ integral_map_equiv em (fun m => fM m * Θδ m) (μ := μ)
  · let F : P.zeroLevi.zeroGroup → δ.Space := fun m => fM m • δ.action m (E x)
    let F₀ : R.zeroGroup → P.normalizedInductionSpace δ ν :=
      fun g => f (g : G) • P.normalizedInductionRep δ ν (g : G) x
    have hcomp : E ∘ F₀ = F ∘ em := by
      funext g
      change E (f (g : G) • P.normalizedInductionRep δ ν (g : G) x) =
        fM (em g : P.zeroLevi.zeroGroup) • δ.action (b g) (E x)
      rw [hfem, map_smul]
      exact congrArg (fun y : δ.Space => f (g : G) • y)
        (P.fullLeviInductionEquiv_symm_action δ ν hP hδ g x)
    have hi := (integrable_map_equiv em F).mp (hI (E x)).1
    rw [← hcomp] at hi
    refine ⟨(E.integrable_comp_iff).mp hi, ?_⟩
    have hTx : T (E x) = ∫ g, (F ∘ em) g ∂μ :=
      (hI (E x)).2.trans (integral_map_equiv em F)
    change isometryConj E.symm T x = ∫ g, F₀ g ∂μ
    calc
      _ = E.symm (T (E x)) := by
        simpa only [LinearIsometryEquiv.symm_apply_apply] using isometryConj_apply E.symm T (E x)
      _ = E.symm (∫ g, (E ∘ F₀) g ∂μ) := congrArg E.symm (hcomp.symm ▸ hTx)
      _ = _ := (congrArg E.symm (E.toLinearIsometry.integral_comp_comm (μ := μ) F₀)).trans
        (E.symm_apply_apply _)

end ParabolicPair

end Langlands.RealReductive
