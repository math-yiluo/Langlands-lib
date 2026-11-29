import Langlands.Global.AdelicFullSourceBruhatSummandEisenstein
import Langlands.Global.AdelicNestedLeviInducingProfiles
import Langlands.Global.AdelicIntertwiningSquareIntegrableExpansionStatement
import Langlands.Global.AdelicEisensteinConvergenceProof
import Langlands.Global.AdelicEisensteinFiniteCompactOperatorComparison
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction
import Langlands.Global.AdelicEisensteinFamilyStandardSource

/-! # A full-source Bruhat summand as a finite combination of lower Eisenstein series -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme

variable {F : Type} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {p : P ⟶ G}
  {K : Subgroup (AdelicGroupPoints F G)}

omit [IsAffineHom G.X.hom] in
/-- The Eisenstein series is linear over a finite index type at points where the terms of
each summand are summable. -/
theorem IsIwasawaCompact.eisensteinSeries_fintype_sum_mul (hK : IsIwasawaCompact p K)
    {κ : Type} [Fintype κ] (w : κ → AdelicGroupPoints F G → ℂ) (β : κ → ℂ)
    (lam : ComplexCharacterParameter F P) (x : AdelicGroupPoints F G)
    (hsum : ∀ i, Summable (hK.eisensteinTerm (w i) lam x)) :
    hK.eisensteinSeries (fun y => ∑ i, β i * w i y) lam x =
      ∑ i, β i * hK.eisensteinSeries (w i) lam x := by
  unfold IsIwasawaCompact.eisensteinSeries
  calc
    _ = ∑' c, ∑ i, β i * hK.eisensteinTerm (w i) lam x c := by
      refine tsum_congr fun c => ?_
      simp only [IsIwasawaCompact.eisensteinTerm, IsIwasawaCompact.parameterTwist,
        Finset.sum_mul, mul_assoc]
    _ = ∑ i, ∑' c, β i * hK.eisensteinTerm (w i) lam x c :=
      Summable.tsum_finsetSum fun i _ => (hsum i).mul_left (β i)
    _ = _ := Finset.sum_congr rfl fun i _ => tsum_mul_left

end Langlands.Global.AdelicGroupPoints

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {fam : StandardParabolicFamily F G}
  {K : Subgroup (AdelicGroupPoints F G)}
  {I Q : StandardIndex F G fam.i fam.ν} (b : fam.StandardBruhatConstantTermData I Q)

local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M Q
local notation "B" => AdelicGroupPoints F M
local notation "low" => fam.intrinsicStandardFamily Q
local notation "j" => (fam.l Q ≫ fam.p Q)
local notation "KM" => K.comap (map F M G j).toMonoidHom
local notation "Param[" J "]" => ComplexCharacterParameter F (fam.P J)

attribute [local instance] isClosedImmersion_p closedU

local instance lowerExpansionIsAffineHomLevi : IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local instance lowerExpansionIsAffineLevi : IsAffine (fam.M Q).X.left := fam.affineM Q
local instance lowerExpansionFiniteTypeLevi : LocallyOfFiniteType (fam.M Q).X.hom := fam.finiteTypeM Q

local notation "root[" sfam "," J "]" =>
  (⟨⟨(sfam).T, (sfam).i, (sfam).ν, (J).val, (sfam).f J⟩, (sfam).isCompatible J⟩ :
    ParabolicRootPresentation ((sfam).p J) ((sfam).l J) ((sfam).a J))

local instance lowerExpansionMonoSplit : Mono (low).i.hom.hom.left := (low).maximalSplit.isSplitSubtorus.mono
local instance lowerExpansionFintypeWeyl : Fintype (relativeWeylGroup (low).i) :=
  @Fintype.ofFinite _ ((low).connectedReductive.finite_relativeWeylGroup _ (low).maximalSplit)
local instance lowerExpansionMonoRoot (J : StandardIndex F M (low).i (low).ν) :
    Mono (CommGroupScheme.groupHom ((low).f J)).hom.hom.left := (root[low,J]).mono_groupHom_f

variable (w : b.FullSourceIndex)

local notation "J" => b.targetIndex w.val
local notation "L" => fam.intrinsicStandardIndex Q J (b.targetIndex_le w.val)
local notation "rL" => root[low,L]
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1
local notation "hAL" => ((low).isCompatible L).splitComponent.1.isSplitSubtorus.1
local notation "transParam" => ((fam.intrinsicNestedParameterEquiv (b.targetIndex_le w.val)).toLinearMap.comp
  (b.transportedParameter w.val))

variable (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A I).toGrp) (hTr : IsSplitTorus r.data.T.toGrp)
  (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  (hI : IsIwasawaCompact (fam.p I) K)
  (hJ : IsIwasawaCompact (fam.p (b.targetIndex w.val)) K)
  (hL : IsIwasawaCompact ((fam.intrinsicStandardFamily Q).p
      (fam.intrinsicStandardIndex Q (b.targetIndex w.val) (b.targetIndex_le w.val)))
    (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom))
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "rhoM" => rho.restrict j
local notation "hsM" => fam.leviSmooth Q
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M hsM

/-- Assume finite expansions of intertwining operators on square-integrable inducing forms.
For a square-integrable inducing form of the source parabolic there are finitely many fixed
square-integrable inducing forms of the intrinsic target parabolic in the outer Levi,
coefficients meromorphic in the parameter with a domain containing the imaginary axis, and
continuous bounded coefficients on the compact subgroup, such that for sufficiently regular
source and transported lower parameters every normalized outer Levi slice of the full-source
Bruhat summand is the transported parameter power of the lifted split point times the finite
combination of the actual lower Eisenstein series. -/
def FullSourceBruhatSummandLowerExpansionStatement : Prop :=
  IntertwiningSquareIntegrableExpansionStatement →
  ∀ (hMax : IsMaximalCompactSubgroup F G K) (hMaxM : IsMaximalCompactSubgroup F M KM),
    IsIwasawaCompact ((low).p (low).bot) KM → IsClosedSubgroup rho →
  ∀ φ : A → ℂ,
    IsSquareIntegrableInducedForm K hMax.1 rho hsmooth hcalc (fam.p I) (fam.iU I) (fam.l I) φ →
    ∃ (κ : Type) (_ : Fintype κ) (v : κ → B → ℂ) (coeff : κ → Param[I] → ℂ) (c : κ → K → ℂ)
      (D : Set Param[I]) (C R Rₗ : ℝ),
      (∀ a, IsSquareIntegrableInducedForm KM hMaxM.1 rhoM hsM hcM
        ((low).p L) ((low).iU L) ((low).l L) (v a)) ∧
      Set.range (imaginaryParameter F (fam.P I)) ⊆ D ∧
      (∀ a, IsMeromorphicInCoordinatesOn (coeff a) D) ∧
      (∀ a, Continuous (c a)) ∧ (∀ a k, ‖c a k‖ ≤ C) ∧
      (∀ lam, (rL).IsRegularParameter hAL hT Rₗ lam →
        ∀ a m, Summable (hL.eisensteinTerm (v a) lam m)) ∧
      ∀ lam : Param[I], r.IsRegularParameter hA hTr R lam →
        (rL).IsRegularParameter hAL hT Rₗ (transParam lam) →
        ∀ (x : fam.relativeSimpleRoots Q → ℝ) (k : K) (m : B),
          fam.normalizedRelativeLeviSlice x k (b.summand hKmin w.val φ lam) m =
            parameterPower F (fam.P J) (b.transportedParameter w.val lam)
                (fam.liftedRelativeSplitPoint (b.targetIndex_le w.val) x).val *
              ∑ a, coeff a lam * c a k * hL.eisensteinSeries (v a) (transParam lam) m

include hI hJ in
set_option maxHeartbeats 4000000 in
theorem fullSourceBruhatSummandLowerExpansion :
    b.FullSourceBruhatSummandLowerExpansionStatement w r hA hTr hKmin hL rho hsmooth hcalc := by
  classical
  intro hE hMax hMaxM hKM hrho φ hφ
  obtain ⟨cj, e, hw, he, -, hval⟩ := b.fullSourceBruhatSummandEisenstein w hKmin hI hJ hL
  have hee (lam : Param[I]) : e lam = b.transportedParameter w.val lam := by
    rw [← he]; rfl
  obtain ⟨n, ψ, co, D, hψ, hD, hco, R₀, hR₀⟩ := hE F G (fam.P I) (fam.M I) (fam.U I)
    (fam.P J) (fam.M J) (fam.U J) (fam.A I) (fam.A J) (fam.p I) (fam.iU I) (fam.l I) (fam.a I) r
    hA hTr (fam.p J) (fam.iU J) (fam.l J) (fam.a J) (root[fam,J]) (b.targetLeviRetraction w.val)
    (b.lift w.val).val cj fam.connectedReductive (fam.isUnipotentRadical I)
    (fam.isUnipotentRadical J) (fam.isIso_subgroupMultiplication_levi_radical J)
    (b.targetLeviRetraction_comp w.val) hw K hI hJ rho hsmooth hcalc φ hMax hrho hφ
  choose rr v c C hC hv hc hcC hslice using fun i : Fin n =>
    fam.nestedLeviInducingProfiles (b.targetIndex_le w.val) rho hsmooth hcalc hMax hMaxM hKM hrho
      (ψ i) (hψ i)
  have hρM : IsClosedSubgroup rhoM :=
    show IsClosedSubgroup (j ≫ rho) from ((fam.isCompatible Q).levi.isClosedSubgroup.comp (fam.isCompatible Q).parabolic.isClosedSubgroup).comp hrho
  choose Rs hRs using fun a : (Σ i : Fin n, Fin (rr i)) =>
    (eisensteinAbsoluteConvergence.{0}).exists_summable_eisensteinTerm (rL) hAL hT
      (low).connectedReductive ((low).isUnipotentRadical L) hL rhoM hsM hcM hMaxM hρM
      (hv a.1 a.2).1
  obtain ⟨Rₗ, hRₗ⟩ := (Set.finite_range Rs).bddAbove
  obtain ⟨C₀, hC₀⟩ := (Set.finite_range C).bddAbove
  have hsum (lam : ComplexCharacterParameter F ((low).P L))
      (hlam : (rL).IsRegularParameter hAL hT Rₗ lam) (a : Σ i : Fin n, Fin (rr i)) (m : B) :
      Summable (hL.eisensteinTerm (v a.1 a.2) lam m) :=
    hRs a lam (fun α hα => (hRₗ ⟨a, rfl⟩).trans_lt (hlam α hα)) m
  refine ⟨Σ i : Fin n, Fin (rr i), inferInstance, fun a => v a.1 a.2, fun a => co a.1,
    fun a => c a.1 a.2, D, C₀, R₀, Rₗ, fun a => hv a.1 a.2, hD, fun a => hco a.1,
    fun a => hc a.1 a.2, fun a k => (hcC a.1 a.2 k).trans (hC₀ ⟨a.1, rfl⟩), hsum, ?_⟩
  intro lam hlam hlamL x k m
  obtain ⟨-, -, hs⟩ := hval φ hφ.1.1 lam
  have hsxk := congrFun (hs x k) m
  rw [hsxk, Pi.smul_apply, smul_eq_mul, hee]
  congr 1
  have hTx : fam.normalizedRelativeLeviSlice x k
      (hI.intertwiningOperator hJ (fam.iU I) (fam.l I) (fam.iU J) cj
        (b.targetLeviRetraction w.val) (b.lift w.val).val φ lam) =
      fun y => ∑ a : (Σ i : Fin n, Fin (rr i)), (co a.1 lam * c a.1 a.2 k) * v a.1 a.2 y := by
    funext y
    unfold normalizedRelativeLeviSlice
    rw [hR₀ lam hlam, Finset.mul_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hslice i x k y
    unfold normalizedRelativeLeviSlice at h
    rw [← mul_assoc, mul_comm _ (co i lam), mul_assoc, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hTx]
  exact hL.eisensteinSeries_fintype_sum_mul (fun a => v a.1 a.2) _ _ m
    (fun a => hsum _ hlamL a m)

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData
