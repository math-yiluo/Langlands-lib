import Langlands.Automorphic.InducedReciprocityTopRestriction
import Langlands.Automorphic.InducedReciprocityUnitary
import Langlands.Automorphic.WeakInductionAssociationProof
import Langlands.ClassFieldTheory.Global.FundamentalClassProof
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilMapExistenceProof
import Langlands.ClassFieldTheory.Local.LocalRelativeClassFormationProof
import Langlands.ClassFieldTheory.Local.WeilReciprocityExistenceProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerDistinctnessReduction
import Langlands.Global.Arithmetic.HarrisProposition48MackeyCharacterProof
import Langlands.Global.Arithmetic.HarrisProposition48MackeyCMProof
import Langlands.Global.Arithmetic.HarrisProposition48MackeyPoleDistinctnessStatement
import Langlands.Global.Arithmetic.HenniartWitnessedGenerator
import Langlands.Global.Factors.RelativeWitnessedLocalClass

/-! # Distinct supercuspidal Mackey components from the pole comparison -/

noncomputable section

set_option autoImplicit false

universe uF uV

namespace Langlands.Global.Harris

open NumberField IsDedekindDomain
open AdelicFunctoriality Langlands.Global.CompletionPadic
open Langlands.Automorphic Langlands.Automorphic.Unramified
open Langlands.ClassFieldTheory.Global RelativeWeilGroup
open Langlands.VirtualRepresentation RelativeGlobal ExactGrothendieckGroup

set_option maxHeartbeats 1200000 in
private theorem sameFiniteComponentsAt_of_inducedLocalClass_eq
    {D C C' L : Type} [Field D] [Field C] [Field C'] [Field L]
    [NumberField D] [NumberField C] [NumberField C'] [NumberField L]
    [Algebra D C] [Algebra D C'] [Algebra D L] [Algebra C L] [Algebra C' L]
    [IsScalarTower D C L] [IsScalarTower D C' L] [IsGalois D L]
    {c : FundamentalClass.ClassFamily.{0}} (hre : FundamentalClass.Restriction c)
    {v : FinitePlace D} {u : FinitePlace L} [u.asIdeal.LiesOver v.asIdeal]
    (e : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v u))
    (ι : KrullLocalMap c D L v) (hι : IsLocalRelativeWeilMap v u e ι)
    (ξ : HeckeCharacter C) (ξ' : HeckeCharacter C')
    (hlocal :
      localExactClass D L c v (inducedReciprocityRepresentation.{0, 0} c D C L hre ξ)
          (inducedReciprocityRepresentation_isContinuous c D C L hre ξ) ι =
        localExactClass D L c v (inducedReciprocityRepresentation.{0, 0} c D C' L hre ξ')
          (inducedReciprocityRepresentation_isContinuous c D C' L hre ξ') ι)
    {n m : ℕ} (hn : n = Module.finrank D C) (hm : m = Module.finrank D C') :
    ∃ (ρ : Fin n → L ≃ₐ[D] L) (ρ' : Fin m → L ≃ₐ[D] L),
      HeckeFamily.SameFiniteComponentsAt (WeakInduction.conjugateNormFamily ξ ρ)
        (WeakInduction.conjugateNormFamily ξ' ρ') u := by
  obtain ⟨ρ, hρ⟩ := localExactClass_restrict_eq_sum_normConjugates hre ξ e ι hι hn
  obtain ⟨ρ', hρ'⟩ := localExactClass_restrict_eq_sum_normConjugates hre ξ' e ι hι hm
  have hsum := congrArg (continuousRestrict (completionWeilMap v u)) hlocal
  rw [hρ, hρ'] at hsum
  let μ := WeakInduction.conjugateNormFamily ξ ρ
  let μ' := WeakInduction.conjugateNormFamily ξ' ρ'
  obtain ⟨f, hf⟩ := LocalWeil.exists_equiv_of_characterClass_sum_eq (towerPadicField v u) e
    (fun i => quasicharacterAt u (residuePrime_eq v u) ((μ i).finiteComponent u))
    (fun i => quasicharacterAt u (residuePrime_eq v u) ((μ' i).finiteComponent u)) hsum
  refine ⟨ρ, ρ', f, fun i => ?_⟩
  ext t
  exact congrArg (fun z : ℂˣ => (z : ℂ)) (DFunLike.congr_fun (hf i) t)

set_option maxHeartbeats 2400000 in
private theorem sameFiniteComponentsAt_of_weakInducedLocalIso
    {D C C' L : Type} [Field D] [Field C] [Field C'] [Field L]
    [NumberField D] [NumberField C] [NumberField C'] [NumberField L]
    [Algebra D C] [Algebra D C'] [Algebra D L] [Algebra C L] [Algebra C' L]
    [IsScalarTower D C L] [IsScalarTower D C' L] [IsGalois D L]
    [IsTotallyComplex D] [IsCMField C] [IsCMField C'] [CompactSpace (AdeleQuotient D)]
    (v : FinitePlace D) (u : FinitePlace L) [u.asIdeal.LiesOver v.asIdeal]
    (ξ : HeckeCharacter C) (ξ' : HeckeCharacter C')
    (hreg : IsRelativelyRegular D ξ) (hreg' : IsRelativelyRegular D ξ')
    (hconj : IsConjugateInverse ξ) (hconj' : IsConjugateInverse ξ')
    {r : ℕ} (T U : CuspidalOperatorRealization D r)
    (hT : HasUnitaryCentralCharacter T) (hU : HasUnitaryCentralCharacter U)
    (hind : T.isoClass.IsWeakAutomorphicInductionOf.{0, 0, uV} ξ)
    (hind' : U.isoClass.IsWeakAutomorphicInductionOf.{0, 0, uV} ξ')
    (P : CuspidalSpectralPresentation.{0, uV} T)
    (P' : CuspidalSpectralPresentation.{0, uV} U)
    (hP : (P.localComponent v).IsSupercuspidal) (hP' : (P'.localComponent v).IsSupercuspidal)
    (hiso : (P.localComponent v).isoClass = (P'.localComponent v).isoClass) :
    ∃ (ρ ρ' : Fin (r + 1) → L ≃ₐ[D] L),
      HeckeFamily.SameFiniteComponentsAt (WeakInduction.conjugateNormFamily ξ ρ)
        (WeakInduction.conjugateNormFamily ξ' ρ') u := by
  choose I hI using Langlands.ClassFieldTheory.Local.localRelativeClassFormation.{0}
  have hI' : ∀ (s : ℕ) [Fact s.Prime],
      (I s).RelativeClassFormation ∧ (I s).ArithmeticNormalization :=
    fun s _ => ⟨(hI s).2.1, (hI s).1⟩
  obtain ⟨c, hc, -⟩ := globalFundamentalClassStatement.{0}.2 I hI'
  have hcar : IsArithmeticClassFamily c := ⟨I, hI', hc⟩
  have hre : FundamentalClass.Restriction c := hc.2.1
  let A := inducedReciprocityRepresentation.{0, 0} c D C L hre ξ
  let A' := inducedReciprocityRepresentation.{0, 0} c D C' L hre ξ'
  have hAi : A.IsIrreducible :=
    inducedReciprocityRepresentation_isIrreducible c D C L hre ξ hreg
  have hAi' : A'.IsIrreducible :=
    inducedReciprocityRepresentation_isIrreducible c D C' L hre ξ' hreg'
  have hAu : A.IsUnitary :=
    inducedReciprocityRepresentation_isUnitary_of_isConjugateInverse c D C L hre hconj
  have hAu' : A'.IsUnitary :=
    inducedReciprocityRepresentation_isUnitary_of_isConjugateInverse c D C' L hre hconj'
  have hassoc : IsWeaklyAssociatedClass.{0, 0, uV} A T.isoClass :=
    weakInductionAssociation.{0, 0, uV} c hcar hre D C L T.isoClass ξ hind
  have hassoc' : IsWeaklyAssociatedClass.{0, 0, uV} A' U.isoClass :=
    weakInductionAssociation.{0, 0, uV} c hcar hre D C' L U.isoClass ξ' hind'
  have hPA : IsWeaklyAssociated A P.spectralSystem :=
    isWeaklyAssociated_of_isWeaklyAssociatedClass.{uV, 0, uV} A T hassoc P
  have hPA' : IsWeaklyAssociated A' P'.spectralSystem :=
    isWeaklyAssociated_of_isWeaklyAssociatedClass.{uV, 0, uV} A' U hassoc' P'
  let K := towerPadicField v u
  obtain ⟨e, he, -⟩ := Langlands.LocalClassField.geometricWeilReciprocityExistenceUniqueness.{0}
    (residuePrime v) K K.canonicalTopologicalData
  obtain ⟨ι, hι⟩ := localRelativeWeilMapExistence.{0} I hI' c hc D L v u e he
  have hlocal : localExactClass D L c v A hPA.1 ι = localExactClass D L c v A' hPA'.1 ι := by
    exact localExactClass_eq_of_associatedSupercuspidalIso.{0, 0, uV} (F := D) (L := L)
      hcar v A A' hAi hAu hAi' hAu' T U hT hU P P' hPA hPA' hP hP' u e ι hι hiso
  exact sameFiniteComponentsAt_of_inducedLocalClass_eq (v := v) (u := u) hre e ι hι ξ ξ'
    hlocal hind.rank_eq hind'.rank_eq

set_option maxHeartbeats 1800000 in
/-- Under the exact-stabilizer condition, distinct Mackey double cosets have
nonisomorphic supercuspidal components above the auxiliary place. Compare their
associated unitary induced Weil representations at that place and then restrict
to the common top completion. -/
theorem proposition48ExactStabilizerSupercuspidalMackeyDistinctness :
    Proposition48ExactStabilizerSupercuspidalMackeyDistinctnessStatement.{uF, uV} := by
  intro Q D hQ
  obtain ⟨hrec, -, hTower, hnormal, -, hcompat, hunique, -, hexact, halg, hreg, hinv, hcomp⟩ := hQ
  let : IsScalarTower Q.E Q.E' Q.L := hTower
  let : IsNormalClosure Q.E Q.E' Q.L := hnormal
  let : Normal Q.E Q.L := IsNormalClosure.normal (K := Q.E')
  let : IsGalois Q.E Q.L := ⟨⟩
  let : IsGalois D Q.L := IsGalois.tower_top_of_isGalois Q.E D Q.L
  let : IsCMField Q.L := CMRealization.isCMField_of_normalClosure Q.E Q.E' Q.L
  let : IsTotallyComplex D := isTotallyComplex_of_algebra Q.E D
  let : CompactSpace (AdeleQuotient D) := compactSpace_adeleQuotient D
  have hParent := (Q.Ps.exactWeilStabilizer_iff_global hcompat hunique Q.e hrec
    Q.ξ Q.χs hcomp).mp hexact
  intro a a' hne r T U hT hU hTa hUa' w _ _ _ P P' hP hP' hiso
  let C := Q.mackeyField D a
  let C' := Q.mackeyField D a'
  let : IsCMField C := CMRealization.isCMField_intermediateField C
  let : IsCMField C' := CMRealization.isCMField_intermediateField C'
  let : Algebra D C :=
    (IntermediateField.inclusion (show D ≤ C from le_sup_left)).toAlgebra
  let : IsScalarTower D C Q.L := .of_algebraMap_eq' rfl
  let : Algebra D C' :=
    (IntermediateField.inclusion (show D ≤ C' from le_sup_left)).toAlgebra
  let : IsScalarTower D C' Q.L := .of_algebraMap_eq' rfl
  obtain ⟨u, hu⟩ := exists_place_above (L := Q.L) w.1
  let : u.asIdeal.LiesOver w.1.asIdeal := hu
  let : w.1.asIdeal.LiesOver Q.Ps.v.asIdeal := w.2
  let : u.asIdeal.LiesOver Q.Ps.v.asIdeal :=
    Ideal.LiesOver.trans u.asIdeal w.1.asIdeal Q.Ps.v.asIdeal
  obtain ⟨-, hreg₁, hconj₁⟩ := mackeyCharacter_inherits Q D a _ halg hreg hinv
  obtain ⟨-, hreg₂, hconj₂⟩ := mackeyCharacter_inherits Q D a' _ halg hreg hinv
  obtain ⟨ρ, ρ', hmatch⟩ := sameFiniteComponentsAt_of_weakInducedLocalIso.{uV}
    (D := D) (C := C) (C' := C') (L := Q.L) w.1 u
    (Q.mackeyCharacter D a) (Q.mackeyCharacter D a') hreg₁ hreg₂ hconj₁ hconj₂
    T U hT hU hTa hUa' P P' hP hP' hiso
  exact Q.not_sameFiniteComponentsAt hunique (fun τ => (hParent τ).mp) D a a' hne ρ ρ' u hmatch

end Langlands.Global.Harris
