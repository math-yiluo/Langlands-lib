import Langlands.Automorphic.GeneralLinearResidualIntervalDatumStatement
import Langlands.Automorphic.GeneralLinearClosedSubspaceForms
import Langlands.Global.Factors.CuspidalSupportSeveralBlocks
import Langlands.Global.Factors.CuspidalSupportUniquenessProof

/-! # The finite-place Speh datum from a one-point interval contribution -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped BigOperators CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

private local instance (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (n : ℕ)
    (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

open GeneralLinearResidual GroupSchemeFunctions PositiveRealTorus AdelicGroupPoints

section ResidualSummand

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r : ℕ}

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)
local notation "hG" => isConnectedReductive_generalLinear F (Fin (r + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Cusp" =>
  canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hG

set_option maxHeartbeats 1000000 in
private theorem cuspidalProjection_eq_zero {P : Submodule ℂ H}
    (hirr : Langlands.Analysis.IsIrreducibleSubrepresentation π P) (hP : ¬ P ≤ Cusp)
    {Q : IrreducibleOperatorSubquotient F r} {j : Q.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization P Q j) (f : Q.subquotient.upper.Space)
    (hf : IsCuspidal F (r + 1) (Q.subquotient.upper.toContinuous f)) :
    Q.subquotient.projection f = 0 := by
  obtain ⟨-, hjinj, hclass, hclosure, -⟩ := hj
  let W := P ⊓ Cusp
  have hclosed : IsClosed (W : Set H) := hirr.1.inter
    (isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hG)
  have hinv (a : AdelicGroupPoints F G) (x : H) (hx : x ∈ W) : π a x ∈ W :=
    ⟨hirr.2.2.1 a x hx.1,
      (canonicalFullAEL2CuspidalSubrepresentation F G centralSplitTorusCharacter parabolicDynamic
        hG).apply_mem_toSubmodule a hx.2⟩
  have hW : W = ⊥ := (hirr.2.2.2 W inf_le_left hclosed hinv).resolve_right
    (fun h => hP (h ▸ inf_le_right))
  have hjP : j (Q.subquotient.projection f) ∈ P := by
    rw [← hclosure]
    exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self j _)
  have hjCusp : j (Q.subquotient.projection f) ∈ Cusp := by
    let T := canonicalTorus F G
    let i := canonicalComponent F G
    let hs := isSplitComponent_canonicalComponent F G
    let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
    let := canonical_finiteIndex F G hG
    obtain ⟨I, hI, ⟨e⟩⟩ := hs.isCentralSplitTorus.isSplitSubtorus.1
    let := Fintype.ofFinite I
    rw [mem_canonicalFullAEL2CuspidalSubmodule_iff]
    exact mem_fullAEL2CuspidalSubmodule_of_isCuspidal F r T i hi I e hs.1.2 parabolicDynamic
      (hclass f) hf
  have hjW : j (Q.subquotient.projection f) ∈ W := ⟨hjP, hjCusp⟩
  rw [hW, Submodule.mem_bot] at hjW
  exact hjinj (hjW.trans (map_zero j).symm)

/-- Every finite-place cuspidal datum of the realized noncuspidal summand has more
than one block. -/
private theorem one_lt_blockCount {P : Submodule ℂ H}
    (hirr : Langlands.Analysis.IsIrreducibleSubrepresentation π P) (hP : ¬ P ≤ Cusp)
    {Q : IrreducibleOperatorSubquotient F r} {j : Q.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization P Q j) {k : ℕ} {n : Fin k → ℕ}
    (hn : ∑ i, (n i + 1) = r + 1) {T : ∀ i, CuspidalOperatorRealization F (n i)}
    (T₀ : ∀ i, CuspidalSpectralPresentation.{0, 0} (T i))
    (h : ∀ i, HasIrreducibleAdmissibleComponents (T₀ i))
    (hQ : IsFiniteInducedConstituent hn T₀ h Q) : 1 < k := by
  obtain ⟨k', n', hn', T', T₀', h', hk', hQ'⟩ :=
    cuspidalSupportExistence_of_cuspidal_projection_eq_zero F r Q
      (cuspidalProjection_eq_zero hirr hP hj)
  obtain ⟨e, -⟩ :=
    cuspidalSupportUniqueness.{0, 0} F r k k' n n' hn hn' T T' T₀ T₀' h h' Q hQ hQ'
  have hcard : k = k' := by simpa using Fintype.card_congr e
  simpa [hcard] using hk'

end ResidualSummand

/-- A one-point spectral contribution gives the Speh multiset of the finite-place datum. -/
theorem generalLinearResidualIntervalDatumReduction :
    GeneralLinearResidualIntervalDatumReductionStatement := by
  intro hInterval F _ _ _ r P hP hcusp Q j hj
  obtain ⟨k, n, hn, T, T₀, h, l, m, d, s, e, S, hQ, hl, hm, hs, hS, hclasses⟩ :=
    hInterval F r P hP hcusp Q j hj
  have hk := one_lt_blockCount hP hcusp hj hn T₀ h hQ
  have hl' : l = 1 :=
    (subsingleton_intervalParameterSlice_iff m (fun i => d i + 1) hl hm
      (fun i => Nat.succ_pos (d i))).mp hs
  subst l
  let positions := Equiv.uniqueSigma (fun i : Fin 1 => Fin (m i))
  let reindex : Fin k ≃ Fin (m default) := e.trans positions
  have hm' : 1 < m default := by
    have hcard : k = m default := by simpa using Fintype.card_congr reindex
    omega
  refine ⟨k, n, hn, T, T₀, h, hQ, m default, d default, S default, hm', hS default, ?_⟩
  let spehClass (i : Fin (m default)) : PositiveRankCuspidalClass F :=
    ⟨d default, ((S default).heckeDeterminantTwist (spehBlockCharacter F (m default) i)).isoClass⟩
  have hmatch (i : Fin k) :
      (⟨n i, (T i).isoClass⟩ : PositiveRankCuspidalClass F) = spehClass (reindex i) := by
    have hi : e i = ⟨default, reindex i⟩ := (positions.symm_apply_apply (e i)).symm
    rw [hclasses i, hi, eq_intervalExponent_of_subsingleton hm hs]
    simp [spehClass, intervalExponent, spehBlockCharacter]
  let classes (i : Fin k) : PositiveRankCuspidalClass F := ⟨n i, (T i).isoClass⟩
  have hcomp : classes = spehClass ∘ reindex := funext hmatch
  change Finset.univ.val.map classes = Finset.univ.val.map spehClass
  rw [hcomp, ← Multiset.map_map, Multiset.map_univ_val_equiv]

end Langlands.Automorphic.DiscreteHeckeIsolation
