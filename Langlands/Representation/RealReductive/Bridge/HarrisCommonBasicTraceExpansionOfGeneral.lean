import Langlands.Representation.RealReductive.Bridge.HarrisUnifiedTermExpansion
import Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence
import Langlands.Shimura.PEL.HarrisCommonBasicTraceExpansion
import Langlands.Representation.RealReductive.BasicCentralCharacterProof

/-! # The common basic trace expansion for the Harris similitude group from the general theory

The common basic trace expansion `HarrisCommonBasicTraceExpansionStatement` follows from the
character expansion of an irreducible admissible representation into basic representations, the
basic properties of basic representations, the comparison of compact-type multiplicities through
the Grothendieck group, and a nonconstant polynomial dependence of infinitesimal characters along
lines of continuous parameters (Clozel–Delorme 1990, §5.2 and Théorème 1). -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal SimilitudeAmbient Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

section Module

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- If a module of a Hilbert representation has an infinitesimal character, then the
Harish-Chandra space of the representation has it. -/
theorem GKModule.hasInfinitesimalCharacterOnHarishChandraModule_of_isOfHilbertRepresentation
    {X : GKModule R} {π : HilbertRepresentation G} (hX : X.IsOfHilbertRepresentation π)
    {ξ : R.envelopingCenter →ₐ[ℂ] ℂ} (hξ : X.HasInfinitesimalCharacter ξ) :
    HasInfinitesimalCharacterOnHarishChandraModule R π.toFrechet ξ := by
  obtain ⟨ρ₀, dπ₀, h₀, e, he⟩ := hX
  exact ⟨ρ₀, dπ₀, h₀,
    HasSpecifiedInfinitesimalCharacter.of_surjective R e.toLinearMap he.2 e.surjective hξ⟩

end Module

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "R" => harrisSimilitude D C
local notation "K" => RealReductiveGroup.maximalCompact R

set_option maxHeartbeats 2000000 in
/-- **The common basic trace expansion from the general theory.** The character expansion of
an irreducible admissible representation into basic representations with the same central and
infinitesimal characters, the basic properties of basic representations (decomposition of
imaginary parameters into tempered pieces, induction, central characters, holomorphy of traces),
the comparison of compact-type multiplicities through the Grothendieck group, the Langlands
decomposition, the Lie algebra of the zero Levi, the infinitesimal character of normalized
induction and the existence of Harish-Chandra parameters give the common basic trace expansion
of the Harris similitude group. -/
theorem harrisCommonBasicTraceExpansion_of_general
    (hS82 : letI : Module.Finite ℚ A := D.finite_rat
      letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      CharacterExpansionTraceStatement.{w, w, h} R)
    (hS83 : letI : Module.Finite ℚ A := D.finite_rat
      letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      BasicImaginaryTemperedStatement.{w, w, h} R)
    (hS52 : InductionBasicStatement.{w, w, h})
    (hS86 : letI : Module.Finite ℚ A := D.finite_rat
      KTypeMultiplicityStatement.{w, w, h} R)
    (hS86' : letI : Module.Finite ℚ A := D.finite_rat
      KTypeMultiplicityStatement.{w, w, max w h} R)
    (hS91 : letI : Module.Finite ℚ A := D.finite_rat
      letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      InducedTraceHolomorphyStatement.{w, w, h} R)
    (hS51 : LanglandsDecompositionStatement.{w, w})
    (hS55 : InducedInfinitesimalCharacterStatement.{w, w, h})
    (hHC : HarishChandraParameterExistenceStatement.{w}) :
    HarrisCommonBasicTraceExpansionStatement.{u,v,w,h} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  have hS84 : BasicCentralCharacterStatement.{w, w, h} R := basicCentralCharacter R
  have hR : RealReductiveGroup.IsInnerType R :=
    connectedRealPointsInnerType _ _ R (harrisSimilitudeConnectedRealPoints D C)
  have hline : BasicLinePolynomialInfinitesimalCharacter.{w, w, h} R :=
    basicLinePolynomialInfinitesimalCharacter_of_induced R hR hS55 hHC
      (basicDataInfinitesimalCharacterData R hR hS51)
  let : MeasurableSpace (⊤ : Subgroup G) := borel _
  have : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
  intro χ μ _ P hχ _
  let φ : G₁ ≃ₜ* (R).zeroGroup := normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)
  have hφμ : (Measure.map φ μ).IsHaarMeasure := φ.isHaarMeasure_map μ
  obtain ⟨hψ, π, e, he, hirr, hadm, hcent, hsplit⟩ :=
    RealRepresentation.exists_expansionInput D C P χ hχ
  obtain ⟨N, a, Pj, δ, ν, ξ, X, Y, hX, hξ, hj, hXY, -, hzero⟩ :=
    hS82 (harrisSimilitudeConnectedRealPoints D C) (splitCharacterOfCenter D C χ) χ⁻¹ π hirr
      hadm hcent hsplit
  obtain ⟨hPnt, hPlift⟩ := RealRepresentation.lift_center_eq_of_isOfHilbertRepresentation D C P
    hψ hX hξ e.toLinearIsometry he
  have hterm := fun j => exists_unifiedTermExpansion.{u,v,w,h} D C χ μ hS83 hS52 hS84 hS91 hline
    (Pj j) (δ j) (ν j) (hj j).1 (hj j).2.2.2 ξ
    (GKModule.hasInfinitesimalCharacterOnHarishChandraModule_of_isOfHilbertRepresentation
      (hj j).2.1 (hj j).2.2.1)
  choose mj Qj lj Bj νj hQj hBj hcptj hmultj htrj using hterm
  let eQ : (Σ j, Fin (mj j)) ≃ Fin (∑ j, mj j) := finSigmaFinEquiv
  let eB : (Σ j, Fin (lj j)) ≃ Fin (∑ j, lj j) := finSigmaFinEquiv
  refine ⟨∑ j, mj j, fun i => Qj (eQ.symm i).1 (eQ.symm i).2, fun i => a (eQ.symm i).1,
    ∑ j, lj j, fun k => Bj (eB.symm k).1 (eB.symm k).2, fun k => νj (eB.symm k).1 (eB.symm k).2,
    fun k => a (eB.symm k).1, fun i => ?_, fun k => hBj _ _, fun k t => hcptj _ _ t, ?_, ?_⟩
  · -- the tempered terms share the infinitesimal character of `P`
    obtain ⟨hQt, hQc, hQnt, hQlift⟩ := hQj (eQ.symm i).1 (eQ.symm i).2
    refine ⟨hQt, hQc, fun z c => ?_⟩
    have := hQnt
    have := hPnt
    rw [hQlift z, hPlift z, smul_one_eq_smul_one_iff, smul_one_eq_smul_one_iff]
  · -- the virtual relation of compact types
    refine harrisCompactVirtualZero_of_finrank D C hS86 _ _ (χ := χ⁻¹) ?_ ?_
    · rintro (_ | i | x)
      · exact hχ
      · exact (hQj _ _).2.1
      · exact (Bj _ _).hasCentralCharacter_constituent 0 x.2
    intro d τ hτ hirrτ
    let mult : RealRepresentation.{u,v,w,h} D C → ℤ := fun Z =>
      (Module.finrank ℂ (gkIntertwiners
        (harishChandraKAction R (harrisHilbertRepresentation D C Z).toFrechet) d τ) : ℤ)
    have hP := RealRepresentation.finrank_gkIntertwiners_eq_sum_of_expansion D C hS86' P hχ e he
      hadm a (fun j => (Pj j).normalizedInduction (δ j) (ν j)) X Y hX (fun j => (hj j).2.1) hXY
      d τ hτ hirrτ
    have hterm : ∀ j, (Module.finrank ℂ (gkIntertwiners
        (harishChandraKAction R ((Pj j).normalizedInduction (δ j) (ν j)).toFrechet) d τ) : ℤ) =
        ∑ k, mult (Qj j k) + ∑ x : Σ k, Fin ((Bj j k).length 0),
          mult ((Bj j x.1).constituent 0 x.2) := by
      intro j
      rw [hmultj j d τ hτ]
      push_cast
      rfl
    have hQsum : ∑ i : Fin (∑ j, mj j), (a (eQ.symm i).1 : ℤ) *
        mult (Qj (eQ.symm i).1 (eQ.symm i).2) = ∑ j, a j * ∑ k, mult (Qj j k) := by
      refine (Equiv.sum_comp eQ.symm
        (fun y : Σ j, Fin (mj j) => (a y.1 : ℤ) * mult (Qj y.1 y.2))).trans ?_
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    have hBsum : ∑ x : Σ k : Fin (∑ j, lj j), Fin ((Bj (eB.symm k).1 (eB.symm k).2).length 0),
        (a (eB.symm x.1).1 : ℤ) * mult ((Bj (eB.symm x.1).1 (eB.symm x.1).2).constituent 0 x.2) =
        ∑ j, a j * ∑ x : Σ k, Fin ((Bj j k).length 0), mult ((Bj j x.1).constituent 0 x.2) := by
      rw [Fintype.sum_sigma]
      refine (Equiv.sum_comp eB.symm (fun y : Σ j, Fin (lj j) =>
        ∑ k' : Fin ((Bj y.1 y.2).length 0),
          (a y.1 : ℤ) * mult ((Bj y.1 y.2).constituent 0 k'))).trans ?_
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_sigma, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton, one_mul, neg_mul, Finset.sum_neg_distrib]
    change mult P + (-∑ i : Fin (∑ j, mj j), (a (eQ.symm i).1 : ℤ) *
        mult (Qj (eQ.symm i).1 (eQ.symm i).2) +
      -∑ x : Σ k : Fin (∑ j, lj j), Fin ((Bj (eB.symm k).1 (eB.symm k).2).length 0),
        (a (eB.symm x.1).1 : ℤ) *
          mult ((Bj (eB.symm x.1).1 (eB.symm x.1).2).constituent 0 x.2)) = 0
    have hP' : mult P = ∑ j, a j * (Module.finrank ℂ (gkIntertwiners
        (harishChandraKAction R ((Pj j).normalizedInduction (δ j) (ν j)).toFrechet) d τ) : ℤ) :=
      hP
    rw [hQsum, hBsum, hP']
    simp_rw [hterm, mul_add, Finset.sum_add_distrib]
    ring
  · -- the trace identity
    intro f _ c hc
    let c' : (Σ j, Fin (mj j)) → ℂ := fun y => c (eQ y)
    have hc' : ∀ y : Σ j, Fin (mj j), (Qj y.1 y.2).HasTrace μ f.toFun (c' y) := by
      intro y
      have h := hc (eQ y)
      simp only at h
      rw [Equiv.symm_apply_apply] at h
      exact h
    obtain ⟨t, tj, htπ, htj, ht⟩ := hzero (Measure.map φ μ) hφμ
      (harrisSimilitudeTestFunction D C f)
    have htj' : ∀ j, tj j = ∑ k, c' ⟨j, k⟩ + ∑ k, (Bj j k).trace f (νj j k) := fun j =>
      HasTraceOn.unique (htj j) (htrj j f (fun k => c' ⟨j, k⟩) fun k => hc' ⟨j, k⟩)
    rw [RealRepresentation.hasTrace_iff_hasTraceOn,
      ← hasTraceOn_map_normOneZeroGroupEquiv_iff σ (D.realPositiveKottwitzHom C)]
    refine (hasTraceOn_iff_of_linearIsometryEquiv e he _ _ _).mpr ?_
    have hQsum : ∑ i : Fin (∑ j, mj j), ((a (eQ.symm i).1 : ℤ) : ℂ) * c i =
        ∑ j, (a j : ℂ) * ∑ k, c' ⟨j, k⟩ := by
      calc ∑ i : Fin (∑ j, mj j), ((a (eQ.symm i).1 : ℤ) : ℂ) * c i
          = ∑ i : Fin (∑ j, mj j),
              (fun y : Σ j, Fin (mj j) => ((a y.1 : ℤ) : ℂ) * c' y) (eQ.symm i) :=
            Finset.sum_congr rfl fun i _ => by simp [c']
        _ = ∑ y : Σ j, Fin (mj j), ((a y.1 : ℤ) : ℂ) * c' y :=
            Equiv.sum_comp eQ.symm (fun y : Σ j, Fin (mj j) => ((a y.1 : ℤ) : ℂ) * c' y)
        _ = ∑ j, (a j : ℂ) * ∑ k, c' ⟨j, k⟩ := by
            rw [Fintype.sum_sigma]
            exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    have hBsum : ∑ k : Fin (∑ j, lj j), ((a (eB.symm k).1 : ℤ) : ℂ) *
        (Bj (eB.symm k).1 (eB.symm k).2).trace f (νj (eB.symm k).1 (eB.symm k).2) =
        ∑ j, (a j : ℂ) * ∑ k, (Bj j k).trace f (νj j k) := by
      refine (Equiv.sum_comp eB.symm (fun y : Σ j, Fin (lj j) =>
        ((a y.1 : ℤ) : ℂ) * (Bj y.1 y.2).trace f (νj y.1 y.2))).trans ?_
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    have hval : ∑ i : Fin (∑ j, mj j), ((a (eQ.symm i).1 : ℤ) : ℂ) * c i +
        ∑ k : Fin (∑ j, lj j), ((a (eB.symm k).1 : ℤ) : ℂ) *
          (Bj (eB.symm k).1 (eB.symm k).2).trace f (νj (eB.symm k).1 (eB.symm k).2) = t := by
      rw [hQsum, hBsum, ht]
      simp_rw [htj', zsmul_eq_mul, mul_add, Finset.sum_add_distrib]
    beta_reduce
    rw [hval]
    exact htπ

/-- **The reduction as a proposition.** The general statements on basic representations and
infinitesimal characters, applied to `harrisSimilitude D C`, imply the common basic trace
expansion `HarrisCommonBasicTraceExpansionStatement D C`. The premises are, in order: the
character expansion into basic representations (`CharacterExpansionTraceStatement`), the
tempered decomposition at imaginary parameters (`BasicImaginaryTemperedStatement`), induction
of basic representations (`InductionBasicStatement`), the comparison of compact-type
multiplicities (`KTypeMultiplicityStatement`, at the two universe levels the proof uses),
holomorphy of induced traces (`InducedTraceHolomorphyStatement`), the Langlands decomposition
(`LanglandsDecompositionStatement`), the infinitesimal character of normalized induction
(`InducedInfinitesimalCharacterStatement`) and the existence of Harish-Chandra parameters
(`HarishChandraParameterExistenceStatement`). -/
def HarrisCommonBasicTraceExpansionReductionStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  letI : MeasurableSpace (⊤ : Subgroup G) := borel _
  haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
  CharacterExpansionTraceStatement.{w, w, h} R →
  BasicImaginaryTemperedStatement.{w, w, h} R →
  InductionBasicStatement.{w, w, h} →
  KTypeMultiplicityStatement.{w, w, h} R →
  KTypeMultiplicityStatement.{w, w, max w h} R →
  InducedTraceHolomorphyStatement.{w, w, h} R →
  LanglandsDecompositionStatement.{w, w} →
  InducedInfinitesimalCharacterStatement.{w, w, h} →
  HarishChandraParameterExistenceStatement.{w} →
  HarrisCommonBasicTraceExpansionStatement.{u,v,w,h} D C

/-- The reduction of the common basic trace expansion to the general statements holds. -/
theorem harrisCommonBasicTraceExpansionReduction :
    HarrisCommonBasicTraceExpansionReductionStatement.{u,v,w,h} D C :=
  fun hS82 hS83 hS52 hS86 hS86' hS91 hS51 hS55 hHC =>
    harrisCommonBasicTraceExpansion_of_general D C hS82 hS83 hS52 hS86 hS86' hS91 hS51 hS55 hHC

section Coefficient

universe a

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- Under the premises of `HarrisCommonBasicTraceExpansionReductionStatement`, the basic trace
expansion
`HarrisBasicTraceExpansionStatement` holds for every finite-dimensional coefficient. -/
theorem harrisBasicTraceExpansion_of_general [FiniteDimensional L W]
    (hS82 : letI : Module.Finite ℚ A := D.finite_rat
      letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      CharacterExpansionTraceStatement.{w, w, h} R)
    (hS83 : letI : Module.Finite ℚ A := D.finite_rat
      letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      BasicImaginaryTemperedStatement.{w, w, h} R)
    (hS52 : InductionBasicStatement.{w, w, h})
    (hS86 : letI : Module.Finite ℚ A := D.finite_rat
      KTypeMultiplicityStatement.{w, w, h} R)
    (hS86' : letI : Module.Finite ℚ A := D.finite_rat
      KTypeMultiplicityStatement.{w, w, max w h} R)
    (hS91 : letI : Module.Finite ℚ A := D.finite_rat
      letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      InducedTraceHolomorphyStatement.{w, w, h} R)
    (hS51 : LanglandsDecompositionStatement.{w, w})
    (hS55 : InducedInfinitesimalCharacterStatement.{w, w, h})
    (hHC : HarishChandraParameterExistenceStatement.{w}) :
    HarrisBasicTraceExpansionStatement.{u,v,w,a,h} D C ρ :=
  harrisBasicTraceExpansion_of_common D C ρ
    (harrisCommonBasicTraceExpansion_of_general D C hS82 hS83 hS52 hS86 hS86' hS91 hS51 hS55 hHC)

end Coefficient

end Langlands.RealReductive.Bridge
