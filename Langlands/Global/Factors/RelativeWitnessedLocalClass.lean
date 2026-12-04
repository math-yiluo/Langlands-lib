import Langlands.Automorphic.AssociatedSupercuspidalInductionProof
import Langlands.Automorphic.SupercuspidalComponent
import Langlands.Global.Factors.RelativeCertifiedPoleComparisonsProof
import Langlands.Global.Factors.RelativePolePairingProof
import Langlands.Representation.Classification.SupercuspidalSupportUniquenessProof
import Langlands.VirtualRepresentation.Global.UnitaryInductionGenerator

/-! # Local class comparison for two witnessed associated pairs -/

noncomputable section

set_option autoImplicit false

universe uF uW uP

namespace Langlands.VirtualRepresentation.RelativeGlobal

open Langlands.Automorphic Langlands.ClassFieldTheory.Global Langlands.Global
open Langlands.Global.CompletionPadic Langlands.Global.AdelicFunctoriality
open Langlands.Global.PoleComparison
open RelativeWeilGroup

section LocalSpaces

variable {F : Type uF} [Field F] [NumberField F]

local instance witnessedRationalGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance witnessedContinuousGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance witnessedSmoothGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance witnessedFormsGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance witnessedLocalSpaceGroup {n : ℕ} {v : FinitePlace F}
    (M : LocalRealization F n v) : AddCommGroup M.Space := Submodule.addCommGroup _

private theorem unitarySupport_eq {p : ℕ} [Fact p.Prime] (K : PadicField.{uF} p)
    {n : ℕ} (hn : 0 < n) :
    letI := K.canonicalTopologicalData.topology
    ∀ (V : SmoothRep.{0, uF, uF} ℂ (GeneralLinear n K.Carrier)), V.IsIrreducible →
      ∀ {a b : PadicSupercuspidal.UnitaryLattice.{uF, uF} K},
        PadicSupercuspidal.IsUnitaryLatticeSupport K V a →
        PadicSupercuspidal.IsUnitaryLatticeSupport K V b →
        a = b := by
  let T := K.canonicalTopologicalData
  let := T.topology
  intro V hV a b ha hb
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  have hst := glSupercuspidalSupportUniqueness.{uF, uF} p K T n hn V hV _ _ hs ht
  congr 1
  exact Multiset.map_injective Subtype.val_injective hst

private theorem witnessedLocalExact_eq_of_support
    {L : Type uF} [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    [CompactSpace (AdeleQuotient F)] {c : FundamentalClass.ClassFamily.{uF}}
    (hc : IsArithmeticClassFamily c) (v : FinitePlace F)
    (d d' : WitnessedGenerator.{uF, uW, uP} F L c v)
    (hAut : d.automorphicElement = d'.automorphicElement) :
    localExactClass F L c v d.weil d.associated.1 d.localMap =
      localExactClass F L c v d'.weil d'.associated.1 d'.localMap := by
  let ψ := HeckeFunctionalEquation.standardFiniteAdditiveComponent F v
  have hcompar := relativeCertifiedPoleComparisons.{uF, uW, uP} F L c hc v ψ
  obtain ⟨-, -, Φ, hΦ, -⟩ := relativePolePairing F L c hc v ψ hcompar
  have heq : Φ ⟨d.weilElement, witnessed_weil_mem d⟩ =
      Φ ⟨d'.weilElement, witnessed_weil_mem d'⟩ := by
    rw [hΦ.1 d, hΦ.1 d']
    exact Subtype.ext hAut
  have hWeil : d.weilElement = d'.weilElement := congrArg Subtype.val (Φ.injective heq)
  let K := padicField v
  exact d.weil_expansion.symm.trans
    ((congrArg (fun (x : LocalWeil.UnitaryLattice.{uF, uW} K) =>
      LocalWeil.realizeExact K (LocalWeil.includeUnitary K x)) hWeil).trans d'.weil_expansion)

set_option maxHeartbeats 1000000 in
/-- Isomorphic supercuspidal components of two unitary associated cuspidal pairs give equal
continuous exact classes of the associated local Weil restrictions. -/
theorem localExactClass_eq_of_associatedSupercuspidalIso
    {L : Type uF} [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    [CompactSpace (AdeleQuotient F)] {c : FundamentalClass.ClassFamily.{uF}}
    (hc : IsArithmeticClassFamily c) (v : FinitePlace F)
    (A A' : FiniteRepresentation.{0, uF, uW} ℂ (RelativeWeilGroup c F L))
    (hAi : A.IsIrreducible) (hAu : A.IsUnitary)
    (hAi' : A'.IsIrreducible) (hAu' : A'.IsUnitary)
    {r : ℕ} (S S' : CuspidalOperatorRealization F r)
    (hS : HasUnitaryCentralCharacter S) (hS' : HasUnitaryCentralCharacter S')
    (P : CuspidalSpectralPresentation.{uF, uP} S)
    (P' : CuspidalSpectralPresentation.{uF, uP} S')
    (hP : IsWeaklyAssociated A P.spectralSystem)
    (hP' : IsWeaklyAssociated A' P'.spectralSystem)
    (hsc : (P.localComponent v).IsSupercuspidal)
    (hsc' : (P'.localComponent v).IsSupercuspidal)
    (w : FinitePlace L) [w.asIdeal.LiesOver v.asIdeal]
    (rec : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v w))
    (ι : Weil.Local.localWeilGroup (padicField v) →ₜ* RelativeWeilGroup c F L)
    (hι : IsLocalRelativeWeilMap v w rec ι)
    (hiso : (P.localComponent v).isoClass = (P'.localComponent v).isoClass) :
    localExactClass F L c v A hP.1 ι = localExactClass F L c v A' hP'.1 ι := by
  obtain ⟨hPi, hPa, -⟩ := hsc
  obtain ⟨hPi', hPa', -⟩ := hsc'
  have hAssoc : IsWeaklyAssociatedClass.{uF, uW, uP} A S.isoClass :=
    (isWeaklyAssociatedClass_isoClass_iff A S).mpr ⟨P, hP⟩
  have hAssoc' : IsWeaklyAssociatedClass.{uF, uW, uP} A' S'.isoClass :=
    (isWeaklyAssociatedClass_isoClass_iff A' S').mpr ⟨P', hP'⟩
  obtain ⟨B, σ, hσ, ⟨b⟩⟩ :=
    associatedSupercuspidalInduction.{uF, uW, uP, uP} c hc F L A S hAi hAu hS
      hAssoc P v hPi hPa
  obtain ⟨B', σ', hσ', ⟨b'⟩⟩ :=
    associatedSupercuspidalInduction.{uF, uW, uP, uP} c hc F L A' S' hAi' hAu' hS'
      hAssoc' P' v hPi' hPa'
  let wAbove : FinitePlacesAbove L v := ⟨w, inferInstance⟩
  let d : WitnessedGenerator.{uF, uW, uP} F L c v :=
    WitnessedGenerator.ofUnitaryInduction F L c v A hAi hAu S P hP
      wAbove rec ι hι hPi hPa B σ hσ b
  let d' : WitnessedGenerator.{uF, uW, uP} F L c v :=
    WitnessedGenerator.ofUnitaryInduction F L c v A' hAi' hAu' S' P' hP'
      wAbove rec ι hι hPi' hPa' B' σ' hσ' b'
  let K := padicField v
  let := K.canonicalTopologicalData.topology
  let := K.canonicalGeneralLinearTopology (r + 1)
  let := K.canonicalTopologicalData.generalLinearTopologicalGroup (r + 1)
  obtain ⟨e⟩ := ((P.localComponent v).isoClass_eq_iff (P'.localComponent v)).mp hiso
  let V := ((P.localComponent v).padicObject hPi hPa).obj
  let V' := ((P'.localComponent v).padicObject hPi' hPa').obj
  have e' : V' ≅ V := (SmoothRep.mkIso e).symm
  have hsup : PadicSupercuspidal.IsUnitaryLatticeSupport K V' d'.automorphicElement :=
    d'.automorphic_support
  have hAut : d.automorphicElement = d'.automorphicElement :=
    unitarySupport_eq K (Nat.succ_pos r) V hPi d.automorphic_support (hsup.of_iso e')
  exact witnessedLocalExact_eq_of_support hc v d d' hAut

end LocalSpaces

end Langlands.VirtualRepresentation.RelativeGlobal
