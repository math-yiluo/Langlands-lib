import Langlands.Covering.CentralCoverStandardEisensteinTestRootClearing
import Langlands.Covering.CentralCoverLocalRootClearing
import Langlands.Covering.CentralCoverEisensteinContinuationTests
import Langlands.Covering.CentralCoverEisensteinMeromorphicContinuation

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj Manifold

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
local notation "pair[" J "]" => coverLeviTestPairing fam J hπ hσ

local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom

/-- The standard covering Eisenstein series has a pointwise meromorphic continuation
with local root products uniform in the evaluation point. -/
def CoverStandardEisensteinRootHyperplaneStatement : Prop :=
  have := hπ
  have := hσ
  have := ‹IsTopologicalGroup E›
  have := hN
  have := h₀
  IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
  ∀ φ : E → ℂ, (Auto I) φ →
    ∃ (EP : X → E → ℂ) (DP : Set X),
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => EP lam g) DP) ∧
      (∃ R : ℝ, ∀ lam, Reg R lam → EP lam = eisensteinSeries (hK I) π σ φ lam) ∧
      ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X) (s₀ : Fin n → ℂ),
        ∃ (S : Finset _) (m : ℕ) (W : Set (Fin n → ℂ)), (S : Set _) ⊆ Roots ∧ IsOpen W ∧ s₀ ∈ W ∧
          ∀ g, ∃ b : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ b W ∧
            ∀ s ∈ W, e s ∈ DP → b s = (∏ β ∈ S, Root β (e s - e s₀)) ^ m * EP (e s) g

set_option maxHeartbeats 6000000 in
theorem coverStandardEisensteinRootHyperplane :
    CoverStandardEisensteinRootHyperplaneStatement fam hK h₀ lifts hπ hσ rho hN hsmooth hcalc I := by
  intro hKmax hrho φ hφ
  classical
  let r := fam.rootPresentation I
  let hA := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
  let hT := fam.maximalSplit.isSplitSubtorus.1
  obtain ⟨n, ⟨e⟩⟩ := exists_complexParameterEquiv fam.connectedReductive (fam.isCompatible I).parabolic
  let _ : FiniteDimensional ℂ X := FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  obtain ⟨EP, ⟨Rreg, hRreg⟩, hLocal⟩ := coverEisensteinMeromorphicContinuation F G
    (fam.P I) (fam.M I) (fam.U I) (fam.A I) (fam.p I) (fam.iU I) (fam.l I) (fam.a I) r hA hT
    fam.connectedReductive (fam.isUnipotentRadical I) E π σ (lifts.representedRadicalLift I)
    hπ hσ (lifts.isLift_representedRadicalLift I) K (hK I) rho hN hrho hsmooth hcalc φ hKmax hφ
  obtain ⟨Γ, DΓ, _, hΓ, hΓclear⟩ := coverStandardEisensteinTestRootClearing fam hK h₀ lifts hπ hσ
    rho hN hsmooth hcalc I hKmax hrho φ hφ
  obtain ⟨Dτ, _, _, _, _, hτ⟩ := coverEisensteinContinuationTests lifts hπ hσ rho hN hrho hsmooth hcalc
    Kinf (fun s => EP (e s)) (fun s => by
      obtain ⟨W, hsW, R, L, _, f, D, hf, hval⟩ := hLocal n e s
      exact ⟨W, hsW, R, L, f, D, hf, hval⟩)
  obtain ⟨lam₀, hlam₀⟩ := positiveChamberNonempty F G (fam.P I) (fam.M I) (fam.A I)
    (fam.p I) (fam.l I) (fam.a I) r hA hT fam.connectedReductive
  have hPoint (s : Fin n → ℂ) : HasLocalMeromorphicData (fun g t => EP (e t) g) s := by
    obtain ⟨W, hsW, R, L, _, f, D, hf, hval⟩ := hLocal n e s
    exact hasLocalMeromorphicData_of_isMeromorphicOn hf
      (UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho R L)
      (φ := fun g t => EP (e t) g) (fun t ht g => congrFun (hval t ht).1 g) hsW
  have hClear (s₀ : Fin n → ℂ) : HasLocalRootClearing Roots Root EP e s₀ := by
    obtain ⟨W, hsW, R, L, hL, f, D, hf, hval⟩ := hLocal n e s₀
    obtain ⟨S, m, Wc, hS, hWo, hsWc, hCleared⟩ := hΓclear n e s₀
    refine coverLocalRootClearing lifts hπ hσ rho hN hrho hsmooth hcalc R L hKmax hK hL Roots Root EP e s₀
      W hsW f D hf (fun t ht => ⟨(hval t ht).1, (hval t ht).1.symm ▸ (hval t ht).2⟩)
      ⟨S, m, Wc, hS, hWo, hsWc, ?_⟩
    intro J H hH ψ hψ hCusp g
    let τ (s : Fin n → ℂ) := pair[J] ψ (lifts.constantTerm J (EP (e s))) g
    have hτMer : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) τ Dτ := (hτ J H hH ψ hψ hCusp g).1
    obtain ⟨b, hb, hbeq⟩ := hCleared J ψ g
    obtain ⟨RΓ, hΓeach⟩ := hΓ J
    obtain ⟨hΓMer, hΓeq⟩ := hΓeach H hH ψ hψ hCusp g
    obtain ⟨O, hOo, hOne, hReg⟩ := exists_isOpen_isRegularParameter r hA hT hlam₀ (max Rreg RΓ) e
    let pr (s : Fin n → ℂ) := (∏ β ∈ S, Root β (e s - e s₀)) ^ m
    have hpr : Continuous pr := (differentiable_centeredLinearProduct Root e s₀ S m).continuous
    obtain ⟨b', hb', hb'eq⟩ := exists_eq_mul_of_eqOn_isOpen (f₁ := τ) (f₂ := fun s => Γ J ψ g (e s))
      (Or.inl hτMer) (Or.inl (hΓMer.2 n e)) hOo hOne
      (fun s hs => by
        have hsR := (hReg s hs).mono r hA hT (le_max_left Rreg RΓ)
        have hsΓ := (hReg s hs).mono r hA hT (le_max_right Rreg RΓ)
        change pair[J] ψ (lifts.constantTerm J (EP (e s))) g = Γ J ψ g (e s)
        rw [hRreg _ hsR, hΓeq _ hsΓ])
      hWo hpr hb (fun s hs hsD => hbeq s hs hsD)
    obtain ⟨T, hTread⟩ := coverCuspidalTestEvaluation_anyExponent hπ hσ
      (lifts.isLift_representedRadicalLift J) rho hN hrho hsmooth hcalc R L H hH ψ hψ hCusp
    let Dloc := Subtype.val '' D
    have hτLoc : DifferentiableOn ℂ τ Dloc := by
      refine (differentiableOn_extendOpens hf.1 (hf.2.2.1 (T g))).congr ?_
      rintro s ⟨t, ht, rfl⟩
      have h := (hTread g (f t)).2
      rw [lifts.coverSubgroupConstantTerm_representedRadicalLift, (hval t ht).1] at h
      rw [extendOpens_coe]
      exact h.symm
    have hI : IsOpen (Wc ∩ Dloc) := hWo.inter (W.isOpen.isOpenMap_subtype_val _ hf.1)
    have hb'Loc : EqOn b' (fun s => pr s * τ s) (Wc ∩ Dloc) := by
      apply EqOn.of_subset_closure (s := (Wc ∩ Dloc) ∩ Dτ)
      · exact fun s hs => hb'eq s hs.1.1 hs.2
      · exact (hb'.mono inter_subset_left).continuousOn
      · exact hpr.continuousOn.mul (hτLoc.mono inter_subset_right).continuousOn
      · exact inter_subset_left
      · intro s hs
        exact hI.inter_closure ⟨hs, hτMer.2.1 s⟩
    refine ⟨b', hb', fun t ht htW => ?_⟩
    have h := hb'Loc (show (t : Fin n → ℂ) ∈ Wc ∩ Dloc from ⟨htW, t, ht, rfl⟩)
    change b' t = pr t * pair[J] ψ (lifts.constantTerm J (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f t))) g
    rw [(hval t ht).1]
    exact h
  obtain ⟨DP, hDP, hRoots⟩ := exists_meromorphicInCoordinatesOn_of_local_rootClearing Roots Root EP e hPoint hClear
  exact ⟨EP, DP, hDP, ⟨Rreg, hRreg⟩, hRoots⟩

end Langlands.Covering.CentralCover
