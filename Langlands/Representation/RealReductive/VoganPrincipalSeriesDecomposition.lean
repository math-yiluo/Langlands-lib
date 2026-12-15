import Langlands.Representation.RealReductive.VoganUnitaryStageConstruction
import Langlands.Representation.RealReductive.CuspidalStagesPairModule
import Langlands.Representation.RealReductive.TemperedInductionDecompositionProof

/-! # Finite decomposition of the unitary stage of a principal series -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean
open Langlands.TraceFormula.IsotypicTrace (restrictAction_irreducible)
open private restrictHilbert characterOfScalarAction from
  Langlands.Representation.RealReductive.TemperedInductionDecompositionProof

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R} {ν : P.ComplexDual}

/-- Normalized induction with imaginary exponent and irreducible unitary coefficient
splits into finitely many irreducible summands, also for groups of inner type. -/
theorem ParabolicPair.exists_isOrthogonalSumOf_normalizedInduction (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (hR : R.IsInnerType) (hσirr : σ.IsIrreducible) (hσunit : σ.IsUnitary)
    (hν : ∀ H, (ν H).re = 0) :
    ∃ (n : ℕ) (pieces : Fin n → HilbertRepresentation.{v,max v w} G),
      (P.normalizedInduction σ ν).IsOrthogonalSumOf pieces := by
  let induced := P.normalizedInduction σ ν
  have hM := P.zeroLevi_isInnerType_of_leviGroup (langlandsDecomposition A G R P hR).2.2.1
  have hσadm : IsAdmissibleLC σ.toFrechet.action P.zeroLevi.maximalCompact :=
    P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hσirr hσunit
  have hσchar := irreducibleAdmissibleCharacters A P.zeroLeviSubgroup P.zeroLevi
    σ.toFrechet hσirr hσadm
  have hσHC := isHarishChandraModuleOf_harishChandra P.zeroLevi σ.toFrechet
  have hσscalar := (hσchar.2 _ _ hσHC).1 hM
  have : Nontrivial σ.toFrechet.Space := hσirr.1
  have : Nontrivial (harishChandraSpace P.zeroLevi σ.toFrechet) :=
    Submodule.nontrivial_iff_ne_bot.mpr (fun hbot => by
      have hclosed : IsClosed ((⊥ : Submodule ℂ σ.toFrechet.Space) : Set σ.toFrechet.Space) := by
        rw [Submodule.bot_coe]
        exact isClosed_singleton
      have hdense := topologicalClosure_harishChandraSpace P.zeroLevi σ.toFrechet
      rw [hbot, hclosed.submodule_topologicalClosure_eq] at hdense
      exact bot_ne_top hdense)
  obtain ⟨χM, hχM⟩ := characterOfScalarAction P.zeroLevi _ hσscalar
  obtain ⟨X, hX⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := ℝ)
    (L := P.zeroLevi.lieAlgebra)
  obtain ⟨g, hT⟩ := P.zeroLevi.exists_thetaStableCartan_conj hM hX
  obtain ⟨H, e, _, _, hTC, _, _, _, _, hInf⟩ :=
    inducedInfinitesimalCharacter A G R P hR _ hT
  obtain ⟨ΛM, hΛM⟩ := harishChandraParameterExistence _ _ hTC χM
  obtain ⟨Λ, χ, _, _, hχ⟩ := (hInf σ ΛM χM hΛM ⟨_, _, hσHC, hχM⟩).1 ν
  obtain ⟨ρ, dπ, hHC, hscalar⟩ := hχ
  have hunit : induced.IsUnitary := P.isUnitary_normalizedInduction σ ν hR hσunit hν
  have hadm : IsAdmissibleLC induced.toFrechet.action R.maximalCompact :=
    P.isAdmissible_normalizedInduction σ ν hσadm
  have hadmHC : IsAdmissibleGKModule ρ :=
    fun d τ hτ => finiteDimensional_gkIntertwiners R induced.toFrechet hadm hHC.1 d τ hτ
  have hlength :=
    ((infinitesimalCharacterFiniteLength.{u, v, max v w} A G R hR χ).2
      _ ρ dπ hHC.2.2 hadmHC hscalar).1
  obtain ⟨n, W, hW, horth, hspan⟩ :=
    unitaryFiniteLengthDecomposition A G R induced ρ dπ hunit hadm hHC hlength
  let summand (i : Fin n) : HilbertRepresentation.{v, max v w} G :=
    restrictHilbert induced (W i) (hW i).1 (hW i).2.2.1
  let ι (i : Fin n) : (summand i).Space →ₗᵢ[ℂ] induced.Space := (W i).subtypeₗᵢ
  have hι (i : Fin n) (g' : G) (x : (summand i).Space) :
      ι i ((summand i).action g' x) = induced.action g' (ι i x) := rfl
  have hirr (i : Fin n) : (summand i).IsIrreducible := by
    have : CompleteSpace (W i) := completeSpace_coe_iff_isComplete.mpr (hW i).1.isComplete
    exact ⟨Submodule.nontrivial_iff_ne_bot.mpr (hW i).2.1,
      restrictAction_irreducible induced.action (W i) (hW i).2.2.1 (hW i).2.2.2⟩
  refine ⟨n, summand, ι, fun i => ⟨hirr i, hι i⟩, ?_,
    exists_eq_sum_of_iSup_range_eq_top (π := induced) (τ := summand) ι ?_⟩
  · intro i j hij x y
    exact (horth hij).inner_eq x.property y.property
  · change (⨆ i, LinearMap.range (W i).subtype) = ⊤
    simpa only [Submodule.range_subtype] using hspan

namespace VoganUnitaryStage

variable (D : VoganUnitaryStage P ν) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)

/-- Induce the original coefficient on the zero Levi of the outer pair. -/
def innerSeries : HilbertRepresentation.{v,max v w} D.outer.zeroLeviSubgroup :=
  D.inner.normalizedInduction (D.inducingRepresentation σ) D.innerExponent

theorem surjective_zeroLeviInclusion : Function.Surjective D.zeroLeviInclusion := by
  intro m
  have hm : (m : G) ∈ D.inner.zeroLeviSubgroup.map D.outer.zeroLeviSubgroup.subtype := by
    rw [D.innerZeroLevi]
    exact m.prop
  obtain ⟨x, hx, he⟩ := hm
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

theorem isIrreducible_inducingRepresentation (hi : σ.IsIrreducible) :
    (D.inducingRepresentation σ).IsIrreducible := by
  refine ⟨hi.1, fun W hW hinv => hi.2 W hW ?_⟩
  intro m
  obtain ⟨x, rfl⟩ := D.surjective_zeroLeviInclusion m
  exact hinv x

theorem isUnitary_inducingRepresentation (hu : σ.IsUnitary) :
    (D.inducingRepresentation σ).IsUnitary := fun x => hu (D.zeroLeviInclusion x)

end VoganUnitaryStage

namespace ParabolicPair

variable (P : ParabolicPair R) (ν : P.ComplexDual)
  (hn : ∀ α ∈ P.positiveRoots, ∀ H, P.IsTraceDual α H → (ν H).re ≤ 0)

local notation "D" => P.unitaryStageOfNonpositive ν hn
local notation "B" => P.negRealParabolic ν

theorem unitaryStageOfNonpositive_decomposition
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (hR : R.IsInnerType) (hi : σ.IsIrreducible) (hu : σ.IsUnitary) :
    ((D).innerSeries σ).IsUnitary ∧
    ∃ (n : ℕ) (pieces : Fin n → HilbertRepresentation.{v,max v w} (D).outer.zeroLeviSubgroup),
      ((D).innerSeries σ).IsOrthogonalSumOf pieces := by
  have hM : (D).zeroLevi.group.IsInnerType :=
    (B).zeroLevi_isInnerType_of_leviGroup (langlandsDecomposition A G R (B) hR).2.2.1
  have hunit := (D).isUnitary_inducingRepresentation σ hu
  have him := P.unitaryStageOfNonpositive_imaginary ν hn
  exact ⟨(D).inner.isUnitary_normalizedInduction _ _ hM hunit him,
    (D).inner.exists_isOrthogonalSumOf_normalizedInduction _ _ hM
      ((D).isIrreducible_inducingRepresentation σ hi) hunit him⟩

end ParabolicPair
end Langlands.RealReductive
