import Langlands.Global.Factors.RelativeTwistWitnessedGenerator
import Langlands.Global.Factors.RelativeCertifiedPoleComparisonsProof
import Langlands.Global.Factors.RelativePolePairingProof
import Langlands.Automorphic.AssociatedAdditiveInputs
import Langlands.Automorphic.CuspidalDeterminantMultipleProof
import Langlands.Automorphic.HeckeDeterminantTwistAssociationProof
import Langlands.Automorphic.HeckeTwist.FiniteLocalTwist
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilTransferProof
import Langlands.Representation.Classification.SupercuspidalSupportUniquenessProof

/-! # Local twist rigidity of witnessed relative pairs -/

noncomputable section

universe uF uW uP

namespace Langlands.VirtualRepresentation.RelativeGlobal

open Langlands.Automorphic Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.PoleComparison
open Langlands.Global.AdelicFunctoriality Langlands.Weil.Local

set_option autoImplicit false

section LocalSpaces

variable {F : Type uF} [Field F] [NumberField F]

local instance witnessedRigidityRationalGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance witnessedRigidityContinuousGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance witnessedRigiditySmoothGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance witnessedRigidityFormsGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance witnessedRigidityLocalSpaceGroup {n : ℕ} {v : FinitePlace F}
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

private theorem weilElement_eq {F E : Type uF} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    [CompactSpace (AdeleQuotient F)] {c : FundamentalClass.ClassFamily.{uF}}
    (hc : RelativeWeilGroup.IsArithmeticClassFamily c) {v : FinitePlace F}
    (d d' : WitnessedGenerator.{uF, uW, uP} F E c v)
    (hAut : d.automorphicElement = d'.automorphicElement) : d.weilElement = d'.weilElement := by
  let ψ := HeckeFunctionalEquation.standardFiniteAdditiveComponent F v
  have hcompar := relativeCertifiedPoleComparisons.{uF, uW, uP} F E c hc v ψ
  obtain ⟨-, -, Φ, hΦ, -⟩ := relativePolePairing F E c hc v ψ hcompar
  have heq : Φ ⟨d.weilElement, witnessed_weil_mem d⟩ =
      Φ ⟨d'.weilElement, witnessed_weil_mem d'⟩ := by
    rw [hΦ.1 d, hΦ.1 d']
    exact Subtype.ext hAut
  exact congrArg Subtype.val (Φ.injective heq)

set_option maxHeartbeats 600000 in
private theorem automorphicElement_eq_twist {F E : Type uF} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    [CompactSpace (AdeleQuotient F)] {c : FundamentalClass.ClassFamily.{uF}} {v : FinitePlace F}
    (d : WitnessedGenerator.{uF, uW, uP} F E c v)
    (Ω : HeckeCharacter F) (χ : Correspondence.QuasiCharacter (padicField v))
    (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1)
    (hΩv : ∀ a : (FiniteCompletion F v)ˣ, Ω.finiteComponent v a = χ a)
    (hstable : ((d.presentation.localComponent v).heckeDeterminantTwist Ω).isoClass =
      (d.presentation.localComponent v).isoClass) :
    d.automorphicElement = PadicSupercuspidal.unitaryCharacterTwistLatticeEquiv
      (padicField v) χ hχ d.automorphicElement := by
  let δ : FiniteLocalGL F (d.rankIndex + 1) v →* ℂˣ :=
    (Ω.finiteLocalDeterminant (d.rankIndex + 1) v).toMonoidHom
  let K := padicField v
  let := K.canonicalTopologicalData.topology
  let M := d.presentation.localComponent v
  let θ : FiniteLocalGL F (d.rankIndex + 1) v →* ℂˣ :=
    χ.toMonoidHom.comp GeneralLinear.determinant
  have hdet : δ = θ := by
    apply MonoidHom.ext
    intro g
    exact (HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det Ω _ v g).trans (hΩv _)
  obtain ⟨q⟩ := ((M.heckeDeterminantTwist Ω).isoClass_eq_iff M).mp hstable
  let := K.canonicalGeneralLinearTopology (d.rankIndex + 1)
  let := K.canonicalTopologicalData.generalLinearTopologicalGroup (d.rankIndex + 1)
  let U := (M.padicObject d.local_irreducible d.local_admissible).obj
  have eqv : (Langlands.twist δ U.representation).Equiv U.representation :=
    (M.heckeDeterminantTwistRepresentationEquiv Ω).trans q
  have eU : (Langlands.twist θ U.representation).Equiv U.representation :=
    hdet ▸ eqv
  have hsup := PadicSupercuspidal.isUnitaryLatticeSupport_characterTwist K
    d.automorphic_support χ hχ
  have hU : U.IsIrreducible := d.local_irreducible
  exact unitarySupport_eq K (Nat.succ_pos d.rankIndex) U hU d.automorphic_support
    (hsup.of_iso (SmoothRep.mkIso eU))

/-- If the local component in a witnessed relative pair is isomorphic to its twist by a
unitary Hecke character, the same character fixes the associated local Weil class in the
continuous exact Grothendieck group. -/
def RelativeWitnessedTwistRigidityStatement : Prop :=
  ∀ (F E : Type uF) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [CompactSpace (AdeleQuotient F)]
    (c : FundamentalClass.ClassFamily.{uF}), RelativeWeilGroup.IsArithmeticClassFamily c →
    ∀ (v : FinitePlace F) (d : WitnessedGenerator.{uF, uW, uP} F E c v)
      (Ω : HeckeCharacter F), Ω.IsUnitary →
      ∀ (e : Correspondence.ReciprocityCandidate (padicField v)),
        Correspondence.IsGeometricReciprocity (padicField v) e →
        ∀ (χ : Correspondence.QuasiCharacter (padicField v)),
          (∀ a : (FiniteCompletion F v)ˣ, Ω.finiteComponent v a = χ a) →
          ((d.presentation.localComponent v).heckeDeterminantTwist Ω).isoClass =
              (d.presentation.localComponent v).isoClass →
          let x := localExactClass F E c v d.weil d.associated.1 d.localMap
          ExactGrothendieckGroup.continuousTwist
            (LocalFactor.RankOne.weilCharacter (padicField v) e χ) x = x

set_option maxHeartbeats 600000 in
/-- Form the twisted witnessed pair and compare both pairs through the pole isometry. -/
theorem relativeWitnessedTwistRigidity : RelativeWitnessedTwistRigidityStatement.{uF, uW, uP} := by
  intro F E _ _ _ _ _ _ _ c hc v d Ω hΩ e he χ hΩv hstable x
  have hχ (a : (FiniteCompletion F v)ˣ) : ‖(χ a : ℂ)‖ = 1 :=
    (congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (hΩv a)).symm.trans (hΩ _)
  let K := padicField v
  obtain ⟨d', hdW, hdA⟩ := d.exists_heckeTwist hc cuspidalDeterminantMultiple
    RelativeWeilGroup.presentedDeterminantMultipleAssociation
    RelativeWeilGroup.localTransferReciprocity Ω hΩ e he χ hχ hΩv
  have hAut := automorphicElement_eq_twist d Ω χ hχ hΩv hstable
  have hWeil := weilElement_eq hc d d' (hAut.trans hdA.symm)
  have hfixed :
      LocalWeil.unitaryFieldCharacterTwistLatticeEquiv K e χ hχ d.weilElement = d.weilElement :=
    hdW.symm.trans hWeil.symm
  have hTwist := Weil.ExactExpansion.unitaryTwist d.weil_expansion
    (LocalFactor.RankOne.weilCharacter K e χ) (LocalWeil.norm_weilCharacter_eq_one K e χ hχ)
  change LocalWeil.realizeExact K (LocalWeil.includeUnitary K
      (LocalWeil.unitaryFieldCharacterTwistLatticeEquiv K e χ hχ d.weilElement)) =
      ExactGrothendieckGroup.continuousTwist
        (LocalFactor.RankOne.weilCharacter K e χ) x at hTwist
  rw [hfixed] at hTwist
  exact hTwist.symm.trans d.weil_expansion

end LocalSpaces

end Langlands.VirtualRepresentation.RelativeGlobal
