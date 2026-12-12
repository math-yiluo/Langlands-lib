import Langlands.Covering.CentralCoverStandardEisensteinTestExpansion
import Langlands.Global.AdelicEisensteinCuspidalTestRootHyperplaneReduction
import Langlands.Analysis.Meromorphic.RootFactorizedExpansion
noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints StandardParabolicFamily
open Langlands.Analysis.Meromorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Aubert.General.RationalPointFamily
open Group.RelativeWeylIndexing

universe u v

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) [Fintype (relativeWeylGroup fam.i)]
  [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ J, IsIwasawaCompact (fam.p J) K)
  (h₀ : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (lifts : CoverStandardRadicalLifts fam π σ) (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (I : StandardIndex F G fam.i fam.ν)

attribute [local instance] StandardParabolicFamily.affineM StandardParabolicFamily.affineP
  StandardParabolicFamily.affineU StandardParabolicFamily.finiteTypeM
  StandardParabolicFamily.closedU StandardParabolicFamily.isClosedImmersion_p

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Reg" => (fam.rootPresentation I).IsRegularParameter
  (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1
local notation "Root" => (fam.rootPresentation I).rootFunctional
  (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1
local notation "Roots" => (fam.rootPresentation I).unipotentRoots
local notation "X" => ComplexCharacterParameter F (fam.P I)
local notation "Auto" L => IsCoverAutomorphicFunctionOn hsmooth hcalc π
  (parabolicCoverSubgroup σ (fam.iU L) (fam.l L) (lifts.representedRadicalLift L))
  (K.comap (ofInfinite F G).toMonoidHom) rho
local notation "qL[" J "]" => (fam.l J ≫ fam.p J)
local notation "iL[" J "]" => ContinuousMonoidHom.toMonoidHom
  (AdelicGroupPoints.map F (fam.M J) G qL[J])
local notation "EL[" J "]" => CoverPullback π iL[J]
local notation "πL[" J "]" => coverPullbackProjection π iL[J]
local notation "σL[" J "]" => coverPullbackRationalLift qL[J] hσ
local notation "pair[" J "]" => coverLeviTestPairing fam J hπ hσ
local notation "Test[" J "]" H => IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
  (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J))
  πL[J] (σL[J]).range H (rho.restrict qL[J])

/-- The standard cuspidal tests of a regular covering Eisenstein series admit scalar
continuations with a common holomorphy domain and a common local root product at each parameter. -/
def CoverStandardEisensteinTestRootClearingStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := hN
  have := h₀
  IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
  ∀ φ : E → ℂ, (Auto I) φ →
    ∃ (Γ : ∀ J : Idx, (EL[J] → ℂ) → E → X → ℂ) (D : Set X),
      IsOpenDenseInCoordinates D ∧
      (∀ J : Idx, ∃ R : ℝ, ∀ (H : Subgroup (InfiniteAdelicGroupPoints F (fam.M J))),
        CompactIwasawa.IsMaximalCompact H → ∀ ψ : EL[J] → ℂ,
          (Test[J] H) ψ → IsCoverCuspidal πL[J] σL[J] ψ → ∀ g : E,
          IsMeromorphicInCoordinatesOn (Γ J ψ g) D ∧
            ∀ lam, Reg R lam →
              pair[J] ψ (lifts.constantTerm J (eisensteinSeries (hK I) π σ φ lam)) g = Γ J ψ g lam) ∧
      ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X) (s₀ : Fin n → ℂ),
        ∃ (S : Finset _) (m : ℕ) (W : Set (Fin n → ℂ)), (S : Set _) ⊆ Roots ∧
          IsOpen W ∧ s₀ ∈ W ∧ ∀ (J : Idx) (ψ : EL[J] → ℂ) (g : E),
            ∃ b : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ b W ∧
              ∀ s ∈ W, e s ∈ D →
                b s = (∏ β ∈ S, Root β (e s - e s₀)) ^ m * Γ J ψ g (e s)

set_option maxHeartbeats 5000000 in
theorem coverStandardEisensteinTestRootClearing :
    CoverStandardEisensteinTestRootClearingStatement fam hK h₀ lifts hπ hσ rho hN hsmooth hcalc I := by
  intro hKmax hrho φ hφ
  classical
  let _ : Finite Idx := fam.finite_standardIndex_of_finite_simpleRoots
  obtain ⟨n₀, ⟨e₀⟩⟩ := exists_complexParameterEquiv fam.connectedReductive (fam.isCompatible I).parabolic
  let _ : FiniteDimensional ℂ X := FiniteDimensional.of_injective e₀.symm.toLinearMap e₀.symm.injective
  choose k forms slope co D hD hMer hPoles R hAgree using
    fun J : Idx => coverStandardEisensteinTestExpansion fam hK h₀ lifts hπ hσ rho hN hsmooth hcalc
      I J hKmax hrho φ hφ
  let Dc := ⋂ J, D J
  have hDc : IsOpenDenseInCoordinates Dc := isOpenDenseInCoordinates_iInter_of_finite hD
  have hsub (J : Idx) : Dc ⊆ D J := iInter_subset D J
  let height (J : Idx) (ψ : EL[J] → ℂ) (g : E) (i : Fin (k J)) (lam : X) :=
    pair[J] ψ (forms J i) g * (hK J).heightPower (slope J i lam) (π g)
  have hheight (J : Idx) (ψ : EL[J] → ℂ) (g : E) (i : Fin (k J))
      (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X) : Differentiable ℂ (height J ψ g i ∘ e) :=
    (differentiable_const _).mul
      (differentiable_heightPower_comp_linearMap (hK J) ((slope J i).comp e.toLinearMap) (π g))
  refine ⟨fun J ψ g lam => ∑ i, co J i lam * height J ψ g i lam, Dc, hDc,
    fun J => ⟨R J, fun H hH ψ hψ hCusp g => ⟨?_, fun lam hlam =>
      hAgree J lam hlam H hH ψ hψ hCusp g⟩⟩, ?_⟩
  · apply isMeromorphicInCoordinatesOn_sum' Finset.univ hDc
    intro i _
    exact ((hMer J i).mul (isMeromorphicInCoordinatesOn_univ (hheight J ψ g i))).mono' hDc
      (fun x hx => ⟨hsub J hx, mem_univ x⟩)
  · intro n e s₀
    obtain ⟨S, m, W, hS, hW, hsW, b, hb, hbeq⟩ :=
      exists_rootPoleData_family (κ := Σ J : Idx, Fin (k J)) (c := fun i => co i.1 i.2)
        (fun i => (hPoles i.1 i.2).mono (hsub i.1)) n e s₀
    refine ⟨S, m, W, hS, hW, hsW, fun J ψ g =>
      ⟨fun s => ∑ i, b ⟨J, i⟩ s * height J ψ g i (e s), ?_, fun s hs hDc' => ?_⟩⟩
    · exact DifferentiableOn.fun_sum fun i _ => (hb ⟨J, i⟩).mul (hheight J ψ g i n e).differentiableOn
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hbeq ⟨J, i⟩ s hs hDc', mul_assoc]

end Langlands.Covering.CentralCover
