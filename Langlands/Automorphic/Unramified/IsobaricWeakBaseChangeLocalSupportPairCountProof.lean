import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalSupportPairCountStatement
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangePairMatchingProof
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeDualFamily
import Langlands.Automorphic.Unramified.PairedSupportGammaOrder
import Langlands.Automorphic.Unramified.PairFamilyGammaOrderProof
import Langlands.Automorphic.Unramified.PairSetupInitialTwist
import Langlands.Automorphic.OperatorDeterminantUnitary
import Langlands.Combinatorics.FiniteOccurrenceMatching
import Langlands.Global.Factors.CuspidalPairGlobalFunctionalEquationProof
import Langlands.Global.HeckeCharacterFiniteOrder

/-! # Pair count of local supercuspidal supports under isobaric weak base change

The proof of `IsobaricWeakBaseChangeLocalSupportPairCountStatement`. The global pair
matching and the equality of sums of orders of gamma factors of pairs give, at `s = 0`,
an equality of sums over pairs of constituents; the order of each local gamma factor
is computed from the supercuspidal supports of the two local components.
-/

noncomputable section

set_option autoImplicit false

universe uK uV uF uE uP uQ

namespace Langlands.Automorphic.Unramified

open Langlands.Correspondence
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open Langlands.Global.CuspidalPairFunctionalEquation Langlands.Global.HeckeFunctionalEquation
open PairedCuspidalPresentation
open scoped Classical

section Counts

variable {α β : Type*}

/-- Mapping a finite sum of multisets is the sum of the mapped multisets. -/
theorem multiset_map_finsetSum {ι : Type*} [Fintype ι] (f : α → β) (S : ι → Multiset α) :
    (∑ a, S a).map f = ∑ a, (S a).map f :=
  map_sum (Multiset.mapAddMonoidHom f) S Finset.univ

/-- The number of equal pairs, counted with multiplicity, between two finite sums of
multisets is the sum of the numbers of equal pairs between the summands. -/
theorem sum_map_count_finsetSum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq β]
    (S : ι → Multiset β) (T : κ → Multiset β) :
    ((∑ a, S a).map fun x => ((∑ b, T b).count x : ℤ)).sum =
      ∑ a, ∑ b, ((S a).map fun x => ((T b).count x : ℤ)).sum := by
  calc ((∑ a, S a).map fun x => ((∑ b, T b).count x : ℤ)).sum
      = ∑ a, ((S a).map fun x => ((∑ b, T b).count x : ℤ)).sum :=
        map_sum (Multiset.sumAddMonoidHom.comp
          (Multiset.mapAddMonoidHom fun x => ((∑ b, T b).count x : ℤ))) S Finset.univ
    _ = ∑ a, ∑ b, ((S a).map fun x => ((T b).count x : ℤ)).sum := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Multiset.count_sum', Nat.cast_sum]
        exact Multiset.sum_map_sum_map (S a) Finset.univ.val

/-- The number of equal pairs between the image of a finite sum of multisets and a finite
sum of multisets is the sum of the numbers of equal pairs between the summands. -/
theorem sum_map_count_map_finsetSum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq β]
    (f : α → β) (S : ι → Multiset α) (T : κ → Multiset β) :
    (((∑ a, S a).map f).map fun x => ((∑ b, T b).count x : ℤ)).sum =
      ∑ a, ∑ b, (((S a).map f).map fun x => ((T b).count x : ℤ)).sum := by
  rw [multiset_map_finsetSum, sum_map_count_finsetSum]

end Counts

section Supports

variable {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
variable {v : FinitePlace F} {p : ℕ} [Fact p.Prime] {hp : residuePrime v = p}
  {K : PadicField.{uK} p}
  {α : letI := (padicFieldAt v hp).algebra
    K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier}

/-- A local component and support attached to a positive-rank cuspidal class are
attached to every equal class. -/
private theorem exists_localSupport_of_eq {a b : PositiveRankCuspidalClass F} (hab : a = b)
    {ρ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear b.rank K.Carrier)}
    (hρ : b.2.HasPadicLocalComponent.{uF, uP, uK, max uK uV} v hp K α ρ)
    {t : Multiset (Σ m : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K m.succPNat)}
    (ht : K.canonicalTopologicalData.IsSupercuspidalSupport ρ
      (t.map (supercuspidalSupportDatum K))) :
    ∃ ρ' : (letI := K.canonicalTopologicalData.topology
        SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear a.rank K.Carrier)),
      a.2.HasPadicLocalComponent.{uF, uP, uK, max uK uV} v hp K α ρ' ∧
        K.canonicalTopologicalData.IsSupercuspidalSupport ρ'
          (t.map (supercuspidalSupportDatum K)) := by
  subst hab
  exact ⟨ρ, hρ, ht⟩

/-- A local supercuspidal support of the class data of a family of paired presentations
is the sum of supports of local components attached to the members of the family, in
the order of the family. -/
theorem exists_localSupports_of_classData {k : ℕ} {r : Fin k → ℕ}
    (X : (i : Fin k) → PairedCuspidalPresentation.{uF, uQ} F (r i)) {D : IsobaricData F}
    (hX : classData X = D)
    {s : Multiset (Σ m : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K m.succPNat)}
    (hs : D.HasLocalSupercuspidalSupport.{uF, uP, uK, uV} v hp K α s) :
    ∃ (ρ : ∀ i, letI := K.canonicalTopologicalData.topology
        SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear (r i + 1) K.Carrier))
      (t : Fin k → Multiset (Σ m : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K m.succPNat)),
      (∀ i, (X i).T.isoClass.HasPadicLocalComponent.{uF, uP, uK, max uK uV} v hp K α (ρ i)) ∧
        (∀ i, K.canonicalTopologicalData.IsSupercuspidalSupport (ρ i)
          ((t i).map (supercuspidalSupportDatum K))) ∧
        s = ∑ i, t i := by
  obtain ⟨b, σ, hσ, ρ, t, hρ, ht, rfl⟩ := hs
  have h : (List.ofFn (fun i => (X i).constituent) : Multiset (PositiveRankCuspidalClass F)) =
      List.ofFn σ := by
    simpa only [classData, Fin.univ_val_map] using hX.trans hσ.symm
  obtain ⟨e, he⟩ := Combinatorics.exists_equiv_of_ofFn_multiset_eq _ σ h
  have key (i : Fin k) := exists_localSupport_of_eq (he i) (hρ (e i)) (ht (e i))
  choose ρ' hρ' ht' using key
  exact ⟨ρ', fun i => t (e i), hρ', ht', (e.sum_comp t).symm⟩

end Supports

section Transfer

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)]
  [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]

set_option maxHeartbeats 2600000 in
/-- The pair count of local supercuspidal supports under isobaric weak base change, from
the pair matching of the two weak transfers and the global inputs of the gamma-factor
engine on both fields. -/
theorem localSupportPairCount_weakBaseChange
    (hEuler : IsobaricWeakBaseChangePairMatchingStatement.{uF, uE, uP, uQ, uP, uQ, 0, 0, 0, 0})
    (hF : ∀ {r t : ℕ}, ∀ D : AutomorphicTwistSetup.{uF, uP}
      (standardGlobalAdditiveCharacter F) r t, D.HasEngineInputs)
    (hE : ∀ {r t : ℕ}, ∀ D : AutomorphicTwistSetup.{uE, uQ}
      (standardGlobalAdditiveCharacter E) r t, D.HasEngineInputs)
    (A B : IsobaricData F) (C D : IsobaricData E)
    (hAu : A.IsUnitary) (hBu : B.IsUnitary) (hCu : C.IsUnitary) (hDu : D.IsUnitary)
    (hCA : C.IsWeakBaseChangeOf.{uF, uE, uP, uQ} A)
    (hDB : D.IsWeakBaseChangeOf.{uF, uE, uP, uQ} B)
    (v : FinitePlace F) (w : FinitePlacesAbove E v) (hw : ∀ w' : FinitePlacesAbove E v, w' = w)
    (p : ℕ) [Fact p.Prime] (KF KE : PadicField.{uK} p)
    (hpF : residuePrime v = p) (hpE : residuePrime w.1 = p)
    (αF : letI := (padicFieldAt v hpF).algebra
      KF.Carrier ≃ₐ[Padic p] (padicFieldAt v hpF).Carrier)
    (αE : letI := (padicFieldAt w.1 hpE).algebra
      KE.Carrier ≃ₐ[Padic p] (padicFieldAt w.1 hpE).Carrier)
    (sA sB : Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} KF r.succPNat))
    (sC sD : Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} KE r.succPNat))
    (hsA : A.HasLocalSupercuspidalSupport.{uF, uP, uK, uV} v hpF KF αF sA)
    (hsB : B.HasLocalSupercuspidalSupport.{uF, uP, uK, uV} v hpF KF αF sB)
    (hsC : C.HasLocalSupercuspidalSupport.{uE, uQ, uK, uV} w.1 hpE KE αE sC)
    (hsD : D.HasLocalSupercuspidalSupport.{uE, uQ, uK, uV} w.1 hpE KE αE sD)
    (huA : IsobaricData.IsUnitarySupport KF sA) (huB : IsobaricData.IsUnitarySupport KF sB)
    (huC : IsobaricData.IsUnitarySupport KE sC) (huD : IsobaricData.IsUnitarySupport KE sD)
    (κ : HeckeCharacter F) (hκ : κ.HasNormKernel E) :
    let χ : Fin (Module.finrank F E) → QuasiCharacter KF := fun i =>
      letI := (padicFieldAt v hpF).algebra
      PadicField.ConductorTransport.quasicharacter (padicFieldAt v hpF) KF αF.symm
        (quasicharacterAt v hpF ((κ ^ (i : ℕ)).finiteComponent v))
    (∑ i : Fin (Module.finrank F E),
        ((sA.map fun x => (⟨x.1, supercuspidalTwist KF (χ i) x.2⟩ :
            Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} KF r.succPNat)).map
          fun x => (sB.count x : ℤ)).sum) =
      (sC.map fun x => (sD.count x : ℤ)).sum := by
  intro χ
  let η (i : Fin (Module.finrank F E)) := κ ^ (i : ℕ)
  have hη (i : Fin (Module.finrank F E)) : (η i).HasFiniteOrder :=
    HeckeCharacter.IsTrivialOnNorm.hasFiniteOrder E (by
      intro x
      rw [ContinuousMonoidHom.pow_apply, hκ.isTrivialOnNorm x, one_pow])
  have hχ (i : Fin (Module.finrank F E)) (y : KF.Carrierˣ)
      (z : (padicFieldAt v hpF).Carrierˣ)
      (hz : (z : (padicFieldAt v hpF).Carrier) = αF (y : KF.Carrier)) :
      χ i y = (η i).finiteComponent v z := by
    have hy : (letI := (padicFieldAt v hpF).algebra
        Units.map αF.toRingEquiv.toRingHom.toMonoidHom y) = z :=
      Units.ext hz.symm
    rw [← hy]
    rfl
  have hχK (i : Fin (Module.finrank F E)) (y : KF.Carrierˣ) : ‖(χ i y : ℂ)‖ = 1 := by
    rw [hχ i y (letI := (padicFieldAt v hpF).algebra
      Units.map αF.toRingEquiv.toRingHom.toMonoidHom y) rfl]
    exact (hη i).isUnitary _
  have hFirst := hCA
  obtain ⟨_, aA, aC, haA, haC, _⟩ := hCA
  obtain ⟨hDB_rank, aB, aD, haB, haD, hSpectraDB⟩ := hDB
  obtain ⟨iA, r, X, hX, hXs⟩ := exists_of_attached hAu haA
  obtain ⟨iB, t, Y, hY, hYs⟩ := exists_of_attached hBu haB
  obtain ⟨iC, m, U, hU, hUs⟩ := exists_of_attached hCu haC
  obtain ⟨iD, n, V, hV, hVs⟩ := exists_of_attached hDu haD
  let P (q : Fin iA × Fin iB) := (X q.1).pairSetup (Y q.2).dual
  let Q (q : Fin iC × Fin iD) := (U q.1).pairSetup (V q.2).dual
  let Dlow (q : (Fin iA × Fin iB) × Fin (Module.finrank F E)) := P q.1
  have hFirst' : (classData U).IsWeakBaseChangeOf.{uF, uE, uP, uQ} (classData X) := by
    rw [hX, hU]
    exact hFirst
  have hSecond' := dualFamily_isWeakBaseChangeOf Y V hY hV hDB_rank aB aD hYs hVs hSpectraDB
  have hMatch := hEuler F E (Fin iA) (Fin iB) (Fin iC) (Fin iD) κ hκ
    (fun i => (X i).T.isoClass) (fun j => (Y j).Td.isoClass)
    (fun k => (U k).T.isoClass) (fun l => (V l).Td.isoClass) P Q
    (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) hFirst' hSecond'
  have hOne : (1 : HeckeCharacter F).HasPrescribedInfinityComponent 1 := by
    apply DFunLike.ext
    intro x
    rfl
  have hOrder := pairRankFamilyGammaOrder (fun q => (Dlow q).initialTwist (η q.2))
    (fun _ => 1) Q (fun _ => hF _) (fun _ => hE _) (fun _ => hOne) hMatch.initialTwist v 0
  let : Unique (FinitePlacesAbove E v) := ⟨⟨w⟩, hw⟩
  rw [Fintype.sum_unique (ι := FinitePlacesAbove E v)] at hOrder
  have hdefault : (default : FinitePlacesAbove E v) = w := rfl
  rw [hdefault] at hOrder
  simp only [AutomorphicTwistSetup.localFactors_initialTwist_one] at hOrder
  obtain ⟨ρA, tA, hρA, htA, rfl⟩ := exists_localSupports_of_classData X hX hsA
  obtain ⟨ρB, tB, hρB, htB, rfl⟩ := exists_localSupports_of_classData Y hY hsB
  obtain ⟨ρC, tC, hρC, htC, rfl⟩ := exists_localSupports_of_classData U hU hsC
  obtain ⟨ρD, tD, hρD, htD, rfl⟩ := exists_localSupports_of_classData V hV hsD
  have hL (q : (Fin iA × Fin iB) × Fin (Module.finrank F E)) :
      meromorphicOrderAt ((Dlow q).localFactors (η q.2) (.inr v)).gamma 0 =
        (((((tA q.1.1).map fun x => (⟨x.1, supercuspidalTwist KF (χ q.2) x.2⟩ :
            Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} KF r.succPNat)).map
          fun x => ((tB q.1.2).count x : ℤ)).sum : ℤ) : WithTop ℤ) :=
    localPairGammaOrder_support (X q.1.1) (Y q.1.2) v (η q.2) hpF KF αF (ρA q.1.1) (ρB q.1.2)
      (hρA q.1.1) (hρB q.1.2) (tA q.1.1) (tB q.1.2) (htA q.1.1) (htB q.1.2)
      (fun x hx => huA.isUnitarizable x (Multiset.mem_sum.mpr ⟨q.1.1, Finset.mem_univ _, hx⟩))
      (fun x hx => huB.isUnitarizable x (Multiset.mem_sum.mpr ⟨q.1.2, Finset.mem_univ _, hx⟩))
      (χ q.2) (hχK q.2) (hχ q.2)
  have hR (q : Fin iC × Fin iD) :
      meromorphicOrderAt ((Q q).localFactors 1 (.inr w.1)).gamma 0 =
        ((((tC q.1).map fun x => ((tD q.2).count x : ℤ)).sum : ℤ) : WithTop ℤ) := by
    have h := localPairGammaOrder_support (U q.1) (V q.2) w.1 1 hpE KE αE (ρC q.1) (ρD q.2)
      (hρC q.1) (hρD q.2) (tC q.1) (tD q.2) (htC q.1) (htD q.2)
      (fun x hx => huC.isUnitarizable x (Multiset.mem_sum.mpr ⟨q.1, Finset.mem_univ _, hx⟩))
      (fun x hx => huD.isUnitarizable x (Multiset.mem_sum.mpr ⟨q.2, Finset.mem_univ _, hx⟩))
      1 (fun _ => by simp) (fun _ _ _ => rfl)
    simpa only [supercuspidalTwist_one, Sigma.eta, Multiset.map_id'] using h
  have hInt : (∑ q : (Fin iA × Fin iB) × Fin (Module.finrank F E),
      ((((tA q.1.1).map fun x => (⟨x.1, supercuspidalTwist KF (χ q.2) x.2⟩ :
            Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} KF r.succPNat)).map
          fun x => ((tB q.1.2).count x : ℤ)).sum)) =
      ∑ q : Fin iC × Fin iD, (((tC q.1).map fun x => ((tD q.2).count x : ℤ)).sum) := by
    apply WithTop.coe_injective
    simp only [WithTop.coe_sum]
    simpa only [hL, hR] using hOrder
  simp only [sum_map_count_map_finsetSum, sum_map_count_finsetSum]
  simp only [Fintype.sum_prod_type] at hInt
  rw [← hInt]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => Finset.sum_comm)

end Transfer

/-- The pair count of local supercuspidal supports under isobaric weak base change. -/
theorem isobaricWeakBaseChangeLocalSupportPairCount :
    IsobaricWeakBaseChangeLocalSupportPairCountStatement.{uK, uV, uF, uE, uP, uQ} := by
  intro F E _ _ _ _ _ _ _ _ _ A B C D hA hB hC hD hCA hDB v w hw p _ KF KE hpF hpE αF αE
    sA sB sC sD hsA hsB hsC hsD huA huB huC huD κ hκ
  exact localSupportPairCount_weakBaseChange
    isobaricWeakBaseChangePairMatching.{uF, uE, uP, uQ, uP, uQ, 0, 0, 0, 0}
    (fun S => S.hasEngineInputs_of_globalEquation cuspidalPairGlobalFunctionalEquation
      (CuspidalWhittaker.exists_adelicCharacter_ne_one F)
      (standardGlobalAdditiveCharacter_diagonal F))
    (fun S => S.hasEngineInputs_of_globalEquation cuspidalPairGlobalFunctionalEquation
      (CuspidalWhittaker.exists_adelicCharacter_ne_one E)
      (standardGlobalAdditiveCharacter_diagonal E))
    A B C D hA hB hC hD hCA hDB v w hw p KF KE hpF hpE αF αE sA sB sC sD hsA hsB hsC hsD
    huA huB huC huD κ hκ

end Langlands.Automorphic.Unramified
