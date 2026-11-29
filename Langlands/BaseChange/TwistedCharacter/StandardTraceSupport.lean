import Langlands.BaseChange.TwistedCharacter.StandardTraceMembership
import Langlands.Representation.Classification.TadicSupportIdentification

/-! # Twisted standard traces at a fixed supercuspidal support -/

noncomputable section

namespace Langlands.BaseChange

open CategoryTheory Classification GeneralLinear HarmonicAnalysis MeasureTheory
open PadicField.TopologicalData

universe u v z

variable {F : Type u} [Field F] [TopologicalSpace F] {p : ℕ} [Fact p.Prime]
  {E : PadicField.{v} p} [Algebra F E.Carrier] (T : E.TopologicalData)
  (hModule : letI := T.topology; IsModuleTopology F E.Carrier)
  (σ : E.Carrier ≃ₐ[F] E.Carrier) {n : ℕ} (hn : 0 < n)

set_option maxHeartbeats 800000 in
include hn in
/-- At a given support it suffices to include the stable standard traces whose
heads have that support. The rank order preserves cuspidal content. -/
theorem stableLanglandsTraceSpan_of_support :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ [T2Space (GeneralLinear n E.Carrier)]
      [LocallyCompactSpace (GeneralLinear n E.Carrier)]
      [TotallyDisconnectedSpace (GeneralLinear n E.Carrier)]
      [MeasurableSpace (GeneralLinear n E.Carrier)] [BorelSpace (GeneralLinear n E.Carrier)]
      (μ : Measure (GeneralLinear n E.Carrier)) [IsFiniteMeasureOnCompacts μ]
      [μ.IsMulLeftInvariant] (L : Submodule ℂ (Distribution (GeneralLinear n E.Carrier)))
      (s : Multiset (CuspidalDatum.{max v z,v} T)),
      (∀ (t : T.TemperedLanglandsDatum.{max v z} n)
        (A : ∀ i, SigmaIntertwiner σ (t.shape.size i) (t.blocks i).representation)
        (π : SmoothRep.{0,v,max v z} ℂ (GeneralLinear n E.Carrier)),
        t.IsLanglandsHead π → T.IsSupercuspidalSupport π s →
        twistedDistribution μ t.standardModule.representation (temperedStandard_isAdmissible T t)
          (temperedStandardSigmaIntertwiner T hModule σ t A).toLinearMap ∈ L) →
      ∀ (π : SmoothRep.{0,v,max v z} ℂ (GeneralLinear n E.Carrier))
        (hπ : π.IsAdmissible), T.IsSupercuspidalSupport π s →
        ∀ A : SigmaIntertwiner σ n π.representation,
          twistedDistribution μ π.representation hπ A.toLinearMap ∈ L := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro _ _ _ _ _ μ _ _ L s hStandard
  have hAll (a : T.Multisegment.{max v z,v}) :
      ∀ (π : SmoothRep.{0,v,max v z} ℂ (GeneralLinear n E.Carrier))
        (hπ : π.IsAdmissible), a.IsLanglandsHead π → T.IsSupercuspidalSupport π s →
        ∀ A : SigmaIntertwiner σ n π.representation,
          twistedDistribution μ π.representation hπ A.toLinearMap ∈ L := by
    induction a using (Multisegment.wellFounded_rankLT (T := T)).induction with
    | h a ih =>
      intro π hπ ha hs A
      have hπirr := Aubert.LanglandsHeadDuality.isIrreducible_of_isLanglandsHead E T ha
      obtain ⟨t, ht, hStable⟩ := exists_sigmaStable_temperedLanglandsHead.{u,v,z}
        F p E T hModule σ n hn π hπirr hπ ⟨A⟩
      obtain ⟨a', ha', hFin, hOrder⟩ := temperedLanglandsHeadOrder.{v,z} p E T n hn t π ht
      have haEq : a' = a :=
        (multisegmentHeadClassification E T n a' a π π ha' ha).mpr ⟨Iso.refl π⟩
      subst a'
      let B (i : Fin t.shape.length) := Classical.choice (hStable i)
      refine twistedDistribution_mem_of_irreducibleHead μ (entrywiseAut σ n) L
        t.standardModule (temperedStandard_isAdmissible T t) hFin
        (temperedStandardSigmaIntertwiner T hModule σ t B) (hStandard t B π ht hs)
        π hπ ht A ?_
      intro D hD hDirr hSub AD
      obtain ⟨b, _, hb⟩ := multisegmentHeadExhaustion.{v,z} E T n D hDirr
      have hba := hOrder b D hb hSub
      have hsa : a.cuspidalContent = s :=
        glSupercuspidalSupportUniqueness.{max v z,v} p E T n hn π hπirr _ _
          (isSupercuspidalSupport_of_isLanglandsHead ha) hs
      have hsD : T.IsSupercuspidalSupport D s :=
        (hba.1.1.trans hsa) ▸ isSupercuspidalSupport_of_isLanglandsHead hb
      exact ih b hba D hD hb hsD AD
  intro π hπ hs A
  have hπirr : π.IsIrreducible := by
    obtain ⟨_, _, _, _, _, _, hi, _⟩ := hs
    exact hi
  obtain ⟨a, _, ha⟩ := multisegmentHeadExhaustion.{v,z} E T n π hπirr
  exact hAll a π hπ ha hs A

end Langlands.BaseChange
