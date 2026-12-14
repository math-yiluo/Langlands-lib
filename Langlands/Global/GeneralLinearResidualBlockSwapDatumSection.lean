import Langlands.Global.GeneralLinearResidualBlockSwapPacketSpan
import Langlands.Automorphic.GeneralLinearCuspidalDatumSectionCuspidalProof
import Langlands.Automorphic.CuspidalOperatorMultiplicityOneProof
import Langlands.Automorphic.ContragredientSymmetry

/-! # Two-block cuspidal datum sections -/
noncomputable section
open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p isIwasawaCompact_p_blockIndex
  relativeBlockParameter)
variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "I" => blockIndex F N B

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
open CompletionPadic (padicField)
open Correspondence (sphericalSubgroup)
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open CuspidalPairPoles (IsTrivialOnSplitCentre)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin N)
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "M" => (r + t + 1)

variable [CompactSpace (AdeleQuotient F)]
private local instance (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (StableAutomorphicFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

open AdelicBlockScalarSections
open Langlands.GeneralLinear (BlockShape)

/-- The two ranks minus one used to index the cuspidal realizations. -/
def blockSwapRanks : Fin 2 → ℕ := ![r, t]

local notation "D" => blockSwapRanks r t

theorem blockSwapRanks_sum : ∑ j, ((D) j + 1) = N := by
  rw [Fin.sum_univ_two]
  change r + 1 + (t + 1) = _
  omega

local notation "hsum" => blockSwapRanks_sum r t

theorem cuspidalDatumShape_blockSwapRanks : cuspidalDatumShape D hsum = B := by
  have h : (fun j => (D) j + 1) = ![r + 1, t + 1] := by funext j; fin_cases j <;> rfl
  have hex {X Y : BlockShape N} (hl : X.length = Y.length) (he : HEq X.size Y.size) : X = Y := by
    cases X; cases Y; simp_all
  exact hex rfl (heq_of_eq h)

/-- The ordered inducing data in the two-block section convention. -/
def blockSwapDatum (T : CuspidalOperatorRealization F r) (T' : CuspidalOperatorRealization F t) :
    ∀ j, CuspidalOperatorRealization F ((D) j) :=
  Fin.cons (α := fun i : Fin 2 => CuspidalOperatorRealization F ((D) i)) T
    (Fin.cons (α := fun i : Fin 1 => CuspidalOperatorRealization F ((D) i.succ))
      (dualRealization T') finZeroElim)

omit [CompactSpace (AdeleQuotient F)] in
private theorem realizedSections_eq {n : ℕ} {C E : BlockShape n} (h : C = E)
    (R : ∀ i, OperatorRealization F (C.size i)) (S : ∀ j, OperatorRealization F (E.size j))
    (he : ∀ i j, HEq i j → HEq (R i) (S j)) :
    RealizedSections F C R = RealizedSections F E S := by
  subst E
  have : R = S := funext fun i => eq_of_heq (he i i HEq.rfl)
  rw [this]

private theorem blockSwap_realizedSections_eq (T : CuspidalOperatorRealization F r)
    (T' : CuspidalOperatorRealization F t) :
    RealizedSections F (cuspidalDatumShape D hsum)
        (datumRealizations D hsum (blockSwapDatum F r t T T')) =
      RealizedSections F B (blockRealizations T T') := by
  apply realizedSections_eq F (cuspidalDatumShape_blockSwapRanks r t)
  intro i j he
  have hij : (i : Fin 2) = (j : Fin 2) := eq_of_heq he
  subst j
  change HEq (datumRealizations D hsum (blockSwapDatum F r t T T') i) (blockRealizations T T' i)
  change Fin 2 at i
  fin_cases i <;> rfl

omit [CompactSpace (AdeleQuotient F)] in
private theorem unipotent_invariance {n : ℕ} (C : BlockShape n)
    (S : ∀ i, OperatorRealization F (C.size i)) {φ : AdelicGL F n → ℂ}
    (hφ : φ ∈ RealizedSections F C S) (u : C.unipotentSubgroup (Adeles F)) (g : AdelicGL F n) :
    φ (u.val * g) = φ g := by
  obtain ⟨x, hx, hu⟩ := Subgroup.mem_map.mp u.property
  rw [← hu]
  exact hφ.1 ⟨x, hx⟩ g

/-- The section conditions agree for the ordered pair and its two-block datum. -/
theorem isSection_iff_blockSwapDatum {T : CuspidalOperatorRealization F r}
    {T' : CuspidalOperatorRealization F t} {φ : AdelicGL F N → ℂ} :
    IsSection T T' φ ↔ IsCuspidalDatumSection D hsum (blockSwapDatum F r t T T') φ := by
  constructor
  · intro hφ
    have hm := isSection_mem_realizedSections hφ
    rw [← blockSwap_realizedSections_eq F r t T T'] at hm
    exact ⟨hφ.1, hφ.2.1, hφ.2.2.1, unipotent_invariance F _ _ hm, hm.2⟩
  · intro hφ
    have hm := hφ.mem_realizedSections
    rw [blockSwap_realizedSections_eq F r t T T'] at hm
    refine ⟨hφ.1, hφ.2.1, hφ.2.2.1, unipotent_invariance F _ _ hm, fun k => ?_⟩
    refine Submodule.span_le.mpr ?_ (hm.2 k)
    rintro _ ⟨v, rfl⟩
    refine Submodule.subset_span ⟨(v (0 : Fin 2), v (1 : Fin 2)), ?_⟩
    funext m
    symm
    exact (Fin.prod_univ_two _).trans rfl

theorem isCuspidalAlong_blockSwapSchemeSection {T : CuspidalOperatorRealization F r}
    {T' : CuspidalOperatorRealization F t} {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ) :
    (fam).IsCuspidalAlong I (blockSwapSchemeSection F r t φ) := by
  have h := ((isSection_iff_blockSwapDatum F r t).mp hφ).isCuspidalAlong
  rw [cuspidalDatumShape_blockSwapRanks r t] at h
  exact h

/-- Dualizing twice recovers the actual space of cusp forms. -/
theorem dualRealization_dualRealization (T : CuspidalOperatorRealization F r) :
    dualRealization (dualRealization T) = T := by
  have h₁ : (dualRealization T).realization.IsContragredientOf T.realization :=
    (cuspidalContragredientExistence F r T).choose_spec
  have h₂ : (dualRealization (dualRealization T)).realization.IsContragredientOf
      (dualRealization T).realization := (cuspidalContragredientExistence F r _).choose_spec
  have he := cuspidalOperatorMultiplicityOne F r (dualRealization (dualRealization T)) T
    (h₂.nonempty_equivalence (CuspidalOperatorRealization.isContragredientOf_symm h₁))
  have hex {X Y : CuspidalOperatorRealization F r} (h : X.realization = Y.realization) : X = Y := by
    cases X; cases Y; simp only at h; subst_vars; rfl
  exact hex he

theorem blockSwapDatum_dualRealization (S : ∀ j, CuspidalOperatorRealization F ((D) j)) :
    blockSwapDatum F r t (S 0) (dualRealization (S 1)) = S := by
  funext i
  fin_cases i
  · rfl
  · exact dualRealization_dualRealization F t (S 1)

end Langlands.Global.GeneralLinearResidual
