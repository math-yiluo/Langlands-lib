import Langlands.Covering.KazhdanPatterson.KPLeviSocleDetection
import Langlands.Representation.Classification.RegularLanglandsHeadReduction

/-! # Endpoint comparison for two orders of covered Levi induction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory SmoothRep
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Classification (IsIrreducibleSocle IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u

private theorem multiplicityOne_of_factorMatching
    {G : Type u} [Group G] {A B D : Rep.{u} ℂ G}
    (hAB : HaveSameJordanHolderFactors A B)
    (hm : HasJordanHolderMultiplicity A D 1) : HasJordanHolderMultiplicity B D 1 := by
  obtain ⟨r, s, t, hs, ht, e, he⟩ := hAB
  have hcount : s.factorMultiplicity D = t.factorMultiplicity D := by
    apply Nat.card_congr
    refine e.subtypeEquiv fun i => ?_
    obtain ⟨iso⟩ := he i
    exact ⟨fun ⟨f⟩ => ⟨iso.symm.trans f⟩, fun ⟨f⟩ => ⟨iso.trans f⟩⟩
  have hmult := HasJordanHolderMultiplicity.unique ⟨r, s, hs, rfl⟩ hm
  exact ⟨r, t, ht, hcount.symm.trans hmult⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)

/-- Two covered Levi inductions with matching factors and the indicated Jacquet
detection have interchanged strong endpoints. Both endpoints occur once in the
first induction. -/
theorem kpLeviInductions_commonEndpoints :
    letI := D.topology
    ∀ (T T' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)),
      T.IsIrreducible → T'.IsIrreducible →
      let Ind := kpLeviInduction.{u, u} σ D hn hIK
      let J := kpLeviJacquet.{u, u} σ D hn hIK
      let A := Ind.obj T
      let B := Ind.obj T'
      HaveSameJordanHolderFactors A.obj B.obj →
      HasJordanHolderMultiplicity (J.obj A).obj T.obj 1 →
      HasJordanHolderMultiplicity (J.obj B).obj T'.obj 1 →
      (∀ W : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K), W.IsIrreducible →
        ∀ q : B ⟶ W, Function.Surjective (hom q) → IsSubquotient T (J.obj W)) →
      (∀ W : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K), W.IsIrreducible →
        ∀ q : A ⟶ W, Function.Surjective (hom q) → IsSubquotient T' (J.obj W)) →
      (∃ Z : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K),
        IsIrreducibleSocle A.representation Z.representation ∧
        HasJordanHolderMultiplicity A.obj Z.obj 1 ∧
        IsIrreducibleHead B.representation Z.representation) ∧
      (∃ L : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K),
        IsIrreducibleHead A.representation L.representation ∧
        HasJordanHolderMultiplicity A.obj L.obj 1 ∧
        IsIrreducibleSocle B.representation L.representation) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro T T' hT hT' Ind J A B hAB hJA hJB hquotB hquotA
  have hfinite : A.HasFiniteLength ∧ B.HasFiniteLength := by
    obtain ⟨_, s, t, hs, ht, _, _⟩ := hAB
    exact ⟨LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength ⟨s, hs⟩,
      LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength ⟨t, ht⟩⟩
  obtain ⟨Z, ⟨hZ, j, hj, _⟩, _⟩ :=
    kpLeviInduction_socle_of_selfJacquetMultiplicityOne σ D hn hIK T hT hfinite.1 hJA
  obtain ⟨L, ⟨hL, k, hk, _⟩, _⟩ :=
    kpLeviInduction_socle_of_selfJacquetMultiplicityOne σ D hn hIK T' hT' hfinite.2 hJB
  let : Z.representation.IsIrreducible := hZ
  let : L.representation.IsIrreducible := hL
  let : Nontrivial Z := CuspidalSupport.nontrivial_of_isIrreducible Z.representation
  let : Nontrivial L := CuspidalSupport.nontrivial_of_isIrreducible L.representation
  let : Nontrivial A := hj.nontrivial
  let : Nontrivial B := hk.nontrivial
  obtain ⟨Z', hZ', q, hq⟩ :=
    RegularHeadExistence.exists_irreducibleQuotient_of_finiteLength B hfinite.2
  obtain ⟨L', hL', p, hp⟩ :=
    RegularHeadExistence.exists_irreducibleQuotient_of_finiteLength A hfinite.1
  have hJ := kpLeviJacquet_mapsShortExactIntertwiners σ D hn hIK
    ((kpLeviParabolicGeometry F r n σ D hn).2.1 I K hIK)
  have hsub (S : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) (hS : S.IsIrreducible)
      (W : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)) (hW : W.IsIrreducible)
      (i : W ⟶ Ind.obj S) (hi : Function.Injective (hom i)) : IsSubquotient S (J.obj W) := by
    obtain ⟨f, hf⟩ := kpLeviJacquet_hasInducingQuotient σ D hn hIK S hS W hW i hi
    exact isSubquotient_iff_exists.mpr ⟨_, 𝟙 _, f, Function.injective_id, hf⟩
  have hZends := Classification.commonEndpoints_of_exactImage J hJ hfinite.1 hfinite.2 hAB
    hT hJA (hsub T hT) hquotB hZ (ofHom j) hj hZ' (ofHom q) hq
  obtain ⟨hLsoc, hLmul, hLhead⟩ := Classification.commonEndpoints_of_exactImage
    J hJ hfinite.2 hfinite.1 (haveSameJordanHolderFactors_symm hAB) hT' hJB
    (hsub T' hT') hquotA hL (ofHom k) hk hL' (ofHom p) hp
  exact ⟨⟨Z, hZends⟩, ⟨L, hLhead,
    multiplicityOne_of_factorMatching (haveSameJordanHolderFactors_symm hAB) hLmul, hLsoc⟩⟩

end Langlands.KazhdanPatterson
