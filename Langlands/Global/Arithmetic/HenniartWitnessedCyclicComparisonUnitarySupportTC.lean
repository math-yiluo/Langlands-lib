import Langlands.Automorphic.Unramified.CyclicBaseChangeUnitarySupportComparisonStatement
import Langlands.Global.Arithmetic.HenniartWitnessedCyclicComparisonTC

/-!
# Compatible witnessed generators from the support comparison for unitary supports

The theorem `exists_witnessedGenerators_cyclicComparisonTC_of_unitarySupport` has the
conclusion of `exists_witnessedGenerators_cyclicComparisonTC`, with
`IsobaricData.CyclicBaseChangeUnitarySupportComparisonStatement` (clause N′ of the
support form of Arthur–Clozel (1989), III.5.1, for local supports of unitary
supercuspidal classes) in place of `Unramified.CyclicStrongBaseChangeSupportStatement`.
The witnessed generators produce lattice elements of both local supports in the image
of the unitary lattice, so the supports are unitary; total complexity of `F` makes
every infinite place of `E` unramified over `F`.
-/

noncomputable section

set_option autoImplicit false

universe uK uW uP uV

namespace Langlands.VirtualRepresentation.RelativeGlobal

open Langlands.Global Langlands.Global.CompletionPadic
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Global.RelativeWeilGroup
open Langlands.Weil.Local Langlands.Automorphic Langlands.Correspondence
open Langlands.Henniart.Numerical
open Langlands.Global.AdelicFunctoriality ExactGrothendieckGroup

private theorem realizeExact_completionWeilLatticeEquiv_unitarySupport
    {F : Type} [Field F] [NumberField F] (v : FinitePlace F)
    {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p) (hp : residuePrime v = p)
    (α : letI := (padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier)
    (x : LocalWeil.UnitaryLattice.{0, uW} (padicField v)) :
    LocalWeil.realizeExact K (LocalWeil.includeUnitary K (completionWeilLatticeEquiv v hp K α x)) =
      continuousRestrict (completionWeilTransport v hp K α)
        (LocalWeil.realizeExact (padicField v) (LocalWeil.includeUnitary (padicField v) x)) :=
  ((continuousRestrict_completionWeilTransport_eq_iff v hp K α x _).mpr rfl).symm

/-- Over a totally complex base field every infinite place of an extension is
unramified: it lies over a complex place (`NumberField.InfinitePlace.isUnramified_iff`). -/
private theorem isUnramifiedAtInfinitePlaces_of_isTotallyComplex (F E : Type*) [Field F]
    [NumberField F] [Field E] [NumberField E] [Algebra F E] [NumberField.IsTotallyComplex F] :
    IsUnramifiedAtInfinitePlaces F E :=
  ⟨fun _ => NumberField.InfinitePlace.isUnramified_iff.mpr
    (Or.inr (NumberField.IsTotallyComplex.isComplex _))⟩

variable {F E L : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field L] [NumberField L] [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
  [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)] [IsGalois F L]
  [NumberField.IsTotallyComplex F] [NumberField.IsTotallyComplex E]
  [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
  {c : FundamentalClass.ClassFamily.{0}}

set_option maxHeartbeats 2000000 in
/-- At a nonsplit completion square, witnesses for a weakly associated pair and
its constituentwise weak cyclic lift can be chosen to give both the restriction
of the exact Weil class and cyclic base change of the local support lattice,
assuming the cyclic base change comparison for unitary supports. -/
theorem exists_witnessedGenerators_cyclicComparisonTC_of_unitarySupport
    (hlTower : LocalRelativeWeilMapTowerStatement.{0})
    (hcalip : CuspidalAllLocalIrreduciblePresentationExistenceStatement.{0, uP})
    (hacc : AssociatedCentralCharacterStatement.{0, uW, uP})
    (hasi : AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP})
    (hunit : IsobaricData.CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, 0, 0, uP, uP})
    (hc : IsArithmeticClassFamily c) (hRestr : FundamentalClass.Restriction c)
    {p : ℕ} [Fact p.Prime] (S : CyclicPrimeStep.{uK} p) (Ch : CyclicBaseChangeMap.{uK, uV} S)
    (hweak : IsWeakCyclicBaseChange S Ch)
    (hCh : ∀ σ : S.Gal, σ ≠ 1 → BaseChange.IsSigmaLiftOnSupercuspidals S.embedding Ch σ)
    (hdegree : Module.finrank F E = S.degree)
    (v : FinitePlace F) (w : FinitePlacesAbove E v)
    (hw : ∀ w' : FinitePlacesAbove E v, w' = w)
    (t : FinitePlacesAbove L v) [t.1.asIdeal.LiesOver w.1.asIdeal]
    (rec : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v t.1))
    (ι : localWeilGroup (padicField v) →ₜ* RelativeWeilGroup c F L)
    (hι : IsLocalRelativeWeilMap v t.1 rec ι)
    (hpF : residuePrime v = p) (hpE : residuePrime w.1 = p)
    (αF : letI := (padicFieldAt v hpF).algebra
      S.base.Carrier ≃ₐ[Padic p] (padicFieldAt v hpF).Carrier)
    (αE : letI := (padicFieldAt w.1 hpE).algebra
      S.top.Carrier ≃ₐ[Padic p] (padicFieldAt w.1 hpE).Carrier)
    (hα : ∀ x : S.base.Carrier,
      αE (S.embedding x) = FiniteExtension.completionMap v w.1 (αF x))
    (A : FiniteRepresentation.{0, 0, uW} ℂ (RelativeWeilGroup c F L))
    (hAirr : A.IsIrreducible) (hAu : A.IsUnitary)
    {r : ℕ} (π : CuspidalOperatorRealization.IsoClass F r)
    (hπ : IsWeaklyAssociatedClass.{0, uW, uP} A π)
    {k : ℕ} (πE : Fin k → PositiveRankCuspidalClass E) :
    letI : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
    ∀ (B : Fin k → FiniteRepresentation.{0, 0, uW} ℂ (RelativeWeilGroup c E L)),
      (∀ i, (B i).IsIrreducible ∧ (B i).IsUnitary ∧ IsWeaklyAssociatedClass.{0, uW, uP}
        (B i) (πE i).2) →
      (letI := relativeGaloisTopology F L
       letI := relativeGaloisTopology E L
       Nonempty (FiniteRepresentation.Equiv
        (FiniteRepresentation.restrict (restrictionInclusion c F L E hRestr).toMonoidHom A)
        (FiniteRepresentation.directSum B))) →
      IsobaricData.IsUnitary (Finset.univ.val.map πE : IsobaricData E) →
      IsobaricData.IsWeakBaseChangeOf.{0, 0, uP, uP} (Finset.univ.val.map πE)
        (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank π)) →
      ∃ (hA : A.IsContinuous) (dF : WitnessedGenerator.{0, uW, uP} F L c v)
        (dE : Fin k → WitnessedGenerator.{0, uW, uP} E L c w.1),
        LocalWeil.realizeExact (padicField v)
          (LocalWeil.includeUnitary (padicField v) dF.weilElement) =
          localExactClass F L c v A hA ι ∧
        continuousRestrict (extensionWeilMap S.base S.top S.embedding)
          (LocalWeil.realizeExact S.base (LocalWeil.includeUnitary S.base
            (completionWeilLatticeEquiv v hpF S.base αF dF.weilElement))) =
          ∑ i, LocalWeil.realizeExact S.top (LocalWeil.includeUnitary S.top
            (completionWeilLatticeEquiv w.1 hpE S.top αE (dE i).weilElement)) ∧
        cyclicBaseChangeLatticeMap S Ch (PadicSupercuspidal.includeUnitary S.base
          (PadicSupercuspidal.carrierUnitaryLatticeEquiv.{uK, 0, uV} S.base
            (completionSupercuspidalLatticeEquiv v hpF S.base αF dF.automorphicElement))) =
          ∑ i, PadicSupercuspidal.includeUnitary S.top
            (PadicSupercuspidal.carrierUnitaryLatticeEquiv.{uK, 0, uV} S.top
              (completionSupercuspidalLatticeEquiv w.1 hpE S.top αE
                (dE i).automorphicElement)) := by
  let := IsGalois.tower_top_of_isGalois F E L
  intro B hB hSum hDE hBC
  obtain ⟨I, hI, hrest⟩ := hc
  let := w.2
  let := t.2
  obtain ⟨recE, hrecE, -⟩ := LocalClassField.geometricWeilReciprocityExistenceUniqueness _
    (towerPadicField w.1 t.1) (towerPadicField w.1 t.1).canonicalTopologicalData
  obtain ⟨g, ψ, hψ, hconj⟩ := hlTower c hrest.2.1 F E L v w.1 t.1 rec ι recE hι hrecE
  have hc' : IsArithmeticClassFamily c := ⟨I, hI, hrest⟩
  obtain ⟨hA, dF, ρF, sF, hρF, hsF, hdF, hLF⟩ :=
    exists_witnessedGenerator_localSupportTC hcalip hacc hasi hc' v A hAirr hAu π hπ t rec ι hι
      S.base hpF αF
  have hDF : (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank π)).IsUnitary := by
    obtain ⟨T, rfl⟩ := π.exists_representative
    exact IsobaricData.isUnitary_ofCuspidal.mpr (T.isUnitarizable_of_hasUnitaryCentralCharacter
      (hasUnitaryCentralCharacter_of_associatedCentralCharacter F L c hacc hc' A T hπ hAu))
  let := S.base.canonicalTopologicalData.topology
  let := S.top.canonicalTopologicalData.topology
  have hattachF : IsobaricData.HasLocalSupercuspidalSupport.{0, uP, uK, uV}
      (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank π)) v hpF S.base αF sF := by
    refine ⟨1, fun _ => PositiveRankCuspidalClass.ofFixedRank π, ?_, fun _ => ρF, fun _ => sF,
      fun _ => hρF, fun _ => hsF, by simp⟩
    simp [IsobaricData.ofCuspidal]
  let tE : FinitePlacesAbove L w.1 := ⟨t.1, inferInstance⟩
  have hE (i : Fin k) := exists_witnessedGenerator_localSupportTC hcalip hacc hasi hc' w.1
    (B i) (hB i).1 (hB i).2.1 (πE i).2 (hB i).2.2 tE recE ψ hψ S.top hpE αE
  choose hcontB dE ρE sE hρE hsE hdE hLE using hE
  let yE (i : Fin k) := PadicSupercuspidal.includeUnitary S.top
    (PadicSupercuspidal.carrierUnitaryLatticeEquiv.{uK, 0, uV} S.top
      (completionSupercuspidalLatticeEquiv w.1 hpE S.top αE (dE i).automorphicElement))
  obtain ⟨s, hs, hLs⟩ := IsobaricData.exists_localSupport_of_family.{0, uP, uK, uV} S.top
    hpE αE πE yE (fun i => ⟨ρE i, sE i, hρE i, hsE i, hLE i⟩)
  let φ : localWeilGroup (padicField w.1) →ₜ* localWeilGroup (padicField v) :=
    (completionWeilMap v w.1).comp (padicFieldAtWeilEquiv w.1 (residuePrime_eq v w.1)).symm
  have hW := continuousRestrict_localExactClass_eq_sum c hrest.2.1 F E L v w.1 ι φ A hA
    ψ B hcontB g hconj hSum
  -- Both supports are unitary: their lattice elements are images of unitary lattice elements.
  have hUF : IsobaricData.IsUnitarySupport S.base sF := ⟨_, hLF⟩
  have hUE : IsobaricData.IsUnitarySupport S.top s :=
    ⟨_, hLs.trans (map_sum (PadicSupercuspidal.includeUnitary S.top) _ _).symm⟩
  have : IsUnramifiedAtInfinitePlaces F E := isUnramifiedAtInfinitePlaces_of_isTotallyComplex F E
  refine ⟨hA, dF, dE, hdF, ?_, ?_⟩
  · rw [realizeExact_completionWeilLatticeEquiv_unitarySupport, hdF,
      continuousRestrict_completionWeilTransport_square v w.1 S.base S.top hpF hpE αF αE
        S.embedding (fun x => (hα x).symm)]
    change continuousRestrict (completionWeilTransport w.1 hpE S.top αE)
      (continuousRestrict φ (localExactClass F L c v A hA ι)) = _
    rw [hW, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hdE i, realizeExact_completionWeilLatticeEquiv_unitarySupport]
  · exact (congrArg (cyclicBaseChangeLatticeMap S Ch) hLF.symm).trans
      ((hunit p S Ch hweak hCh F E hdegree _ _ hDF hDE hBC v w hw hpF hpE αF αE hα sF s hattachF hs
        hUF hUE).trans hLs)

end Langlands.VirtualRepresentation.RelativeGlobal
