import Langlands.Covering.KazhdanPatterson.CoverCuspidalSplittingProof
import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryStatements
import Langlands.Covering.KazhdanPatterson.CoverLeviFunctorBasics
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Representation.Aubert.General.GeometricFullLeviTerm
import Langlands.Representation.Category.IrreducibleSubquotientExistence
import Langlands.Representation.Classification.SegmentSocleJacquetReduction
import Langlands.Representation.Classification.SegmentHeadSupportGeneric
import Langlands.Representation.Filtration.ExactFamilyLengthProof
import Langlands.Representation.Filtration.ExactFunctorIrreducibility

/-! # Jacquet detection for cuspidal induction from a uniform covered Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General CuspidalSupport
open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n d : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The normalized Jacquet module inside the entire coarse Levi is the original object. -/
def kpLeviJacquet_identityIso (J : Finset (Fin (r - 1)))
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J)) :
    letI := D.topology
    (kpLeviJacquet σ D hn (Finset.Subset.rfl : J ⊆ J)).obj X ≅ X := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact leviFullJacquetIso (kpStandardLevi_isClosed σ D hn J)
    (kpStandardLevi_mono σ (Finset.Subset.rfl : J ⊆ J))
    (kpStandard_isSemidirectDecomposition_of_subset σ D hn (Finset.Subset.rfl : J ⊆ J))
    (kpStandardUnipotent_isClosed σ D hn J) rfl X ≪≫ conjugationFunctorOneIso _ X

/-- Exactness of covered standard-Levi Jacquet restriction follows from compact containment
in the relative radical. -/
theorem kpLeviJacquet_isExact {J K : Finset (Fin (r - 1))} (hJK : J ⊆ K) :
    letI := D.topology
    Derivative.Mirabolic.MapsShortExactIntertwiners (kpLeviJacquet.{u, u} σ D hn hJK) := by
  let : TopologicalSpace σ.Extension := D.topology
  exact kpLeviJacquet_mapsShortExactIntertwiners σ D hn hJK
    ((kpLeviParabolicGeometry F r n σ D hn).2.1 J K hJK)

private theorem isKPStandardCuspidal_of_isSubquotient (J : Finset (Fin (r - 1)))
    {A X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J)}
    (hA : IsKPStandardCuspidal σ D hn J A)
    (hX : letI := D.topology; SmoothRep.IsSubquotient X A) :
    IsKPStandardCuspidal σ D hn J X := by
  let : TopologicalSpace σ.Extension := D.topology
  intro I hIJ
  have hAX := ExactSmoothTransport.map_isSubquotient (kpLeviJacquet σ D hn hIJ.subset)
    (kpLeviJacquet_isExact σ D hn hIJ.subset) hX
  exact Classification.SegmentHeadSupport.subsingleton_of_isSubquotient hAX (hA I hIJ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugate covered standard Levis have associated linear shapes. -/
theorem levisAssociated_of_kpWeylAssociate (I J : Finset (Fin (r - 1))) (g : σ.Extension)
    (hg : KPWeylAssociate σ I J g)
    (hc : ∀ x : σ.Extension, x ∈ kpStandardLevi σ J ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I) :
    LevisAssociated (F := F) (kpRootShape r I) (kpRootShape r J) := by
  obtain ⟨w, hw⟩ := hg
  refine ⟨⟨w, ?_⟩⟩
  unfold ConjugatesLevi
  ext x
  rw [Subgroup.mem_map_equiv]
  change (permutation r F w)⁻¹ * x * permutation r F w ∈ (kpRootShape r I).leviSubgroup F ↔
    x ∈ (kpRootShape r J).leviSubgroup F
  obtain ⟨y, rfl⟩ := projection_surjective σ x
  have hy := hc y
  rw [mem_kpStandardLevi, mem_kpStandardLevi, map_mul, map_mul, map_inv, hw] at hy
  exact hy.symm

set_option maxHeartbeats 1500000 in
/-- Every nonzero subquotient of the Jacquet restriction of a uniform cuspidal induction is
detected by further restriction to the uniform Levi. The target must contain that Levi. -/
theorem kpUniformJacquet_detects_nontrivial
    (hgeo : KPLeviCuspidalGeometricLemmaStatement.{u}) (hstages : KPLeviParabolicStagesStatement.{u})
    (I J K : Finset (Fin (r - 1))) (hIK : I ⊆ K) (hJK : J ⊆ K)
    (hd : 0 < d) (hI : ∀ i, (kpRootShape r I).size i = d)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : IsKPStandardCuspidal σ D hn I A)
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (hX : letI := D.topology;
      SmoothRep.IsSubquotient X ((kpLeviJacquet σ D hn hJK).obj ((kpLeviInduction σ D hn hIK).obj A)))
    (hXne : letI := D.topology; Nontrivial X) :
    letI := D.topology
    ∃ hIJ : I ⊆ J, Nontrivial ((kpLeviJacquet σ D hn hIJ).obj X) := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let Y := (kpLeviInduction σ D hn hIK).obj A
  let P (k : ℕ) := ∃ L : Finset (Fin (r - 1)), ∃ hLJ : L ⊆ J,
    L.card = k ∧ Nontrivial ((kpLeviJacquet σ D hn hLJ).obj X)
  have hP : ∃ k, P k := by
    let : Nontrivial X := hXne
    refine ⟨J.card, J, Finset.Subset.rfl, rfl, ?_⟩
    exact (SmoothRep.equivOfIso (kpLeviJacquet_identityIso σ D hn J X)).symm.toLinearEquiv.injective.nontrivial
  obtain ⟨L, hLJ, hLcard, hLXne⟩ := Nat.find_spec hP
  let XL := (kpLeviJacquet σ D hn hLJ).obj X
  have hXLC : IsKPStandardCuspidal σ D hn L XL := by
    intro R hRL
    by_contra hne
    let : Nontrivial ((kpLeviJacquet σ D hn hLJ ⋙ kpLeviJacquet σ D hn hRL.subset).obj X) :=
      not_subsingleton_iff_nontrivial.mp hne
    obtain ⟨e⟩ := (hstages F r n σ D hn).1 R L J hRL.subset hLJ
    have hRX : Nontrivial ((kpLeviJacquet σ D hn (hRL.subset.trans hLJ)).obj X) :=
      (SmoothRep.equivOfIso (e.app X)).toLinearEquiv.injective.nontrivial
    have hlt : R.card < Nat.find hP := (Finset.card_lt_card hRL).trans_eq hLcard
    exact (Nat.find_min hP hlt) ⟨R, hRL.subset.trans hLJ, rfl, hRX⟩
  let : Nontrivial XL := hLXne
  obtain ⟨Z, hZirr, hZ⟩ := SmoothRep.exists_isIrreducible_isSubquotient_of_nontrivial XL
  have hZc := isKPStandardCuspidal_of_isSubquotient σ D hn L hXLC hZ
  have hXL := ExactSmoothTransport.map_isSubquotient (kpLeviJacquet σ D hn hLJ)
    (kpLeviJacquet_isExact σ D hn hLJ) hX
  obtain ⟨e⟩ := (hstages F r n σ D hn).1 L J K hLJ hJK
  have hZ' := smoothSubquotientTransitivity ℂ _ _ XL Z hZ (hXL.of_iso_right (e.app Y))
  obtain ⟨m, s, full, g, hfull, hproper, _, _⟩ := hgeo F r n σ D hn I L K hIK
    (hLJ.trans hJK) A hA
  obtain ⟨j, hj⟩ := s.exists_smoothGradedObject_subquotient hZirr hZ'
  have hjfull : j ∈ full := by
    by_contra h
    obtain hzero | ⟨L', hL', _, _, _, _, ⟨E⟩⟩ := hproper j h
    · have hzs := Classification.SegmentHeadSupport.subsingleton_of_isSubquotient hj hzero
      exact (not_nontrivial_iff_subsingleton.mpr hzs)
        (Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hZirr)
    · exact (kpLeviCuspidalSplitting F r n σ D hn).1 L L' hL' _ Z hZirr hZc (hj.of_iso_right E)
  obtain ⟨_, hg, hc, _⟩ := hfull j hjfull
  obtain ⟨⟨w, hw⟩⟩ := levisAssociated_of_kpWeylAssociate σ I L (g j) hg hc
  have hL : ∀ k, (kpRootShape r L).size k = d := by
    intro k
    obtain ⟨i, rfl⟩ := TotalConjugatingCount.blockMap_surjective hw k
    rw [TotalConjugatingCount.size_blockMap hw, hI]
  have hshape := Classification.SegmentSocleJacquetReduction.blockShape_eq_of_size_eq hd _ _ hI hL
  have hIL : I = L := by
    simpa only [leviRootSubsetEquiv_kpRootShape] using congrArg (BlockShape.leviRootSubsetEquiv r) hshape
  subst L
  exact ⟨hLJ, hLXne⟩

set_option maxHeartbeats 1500000 in
/-- The uniform Jacquet module bounds the composition length of any subquotient in the range of
uniform cuspidal detection. -/
theorem kpUniformJacquet_repLength_le
    (hgeo : KPLeviCuspidalGeometricLemmaStatement.{u}) (hstages : KPLeviParabolicStagesStatement.{u})
    (I J K : Finset (Fin (r - 1))) (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (hd : 0 < d) (hI : ∀ i, (kpRootShape r I).size i = d)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : IsKPStandardCuspidal σ D hn I A)
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (hX : letI := D.topology; SmoothRep.IsSubquotient X
      ((kpLeviJacquet σ D hn hJK).obj ((kpLeviInduction σ D hn (hIJ.trans hJK)).obj A)))
    (b : ℕ) (hb : letI := D.topology;
      repLength ((kpLeviJacquet σ D hn hIJ).obj X).representation ≤ (b : ℕ∞)) :
    letI := D.topology
    repLength X.representation ≤ (b : ℕ∞) := by
  let : TopologicalSpace σ.Extension := D.topology
  let R := kpLeviJacquet σ D hn hIJ
  have hdet (W : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
      (hW : SmoothRep.IsSubquotient W X) (hWne : Nontrivial W) : Nontrivial (R.obj W) := by
    obtain ⟨_, hRne⟩ := kpUniformJacquet_detects_nontrivial σ D hn hgeo hstages
      I J K (hIJ.trans hJK) hJK hd hI A hA W
      (Classification.SegmentHeadSupport.isSubquotient_trans hW hX) hWne
    exact hRne
  have hlen := ExactFamilyLength.length_bound_of_detects_subquotients X
    (H := fun _ : Unit => kpStandardLevi σ I) (fun _ => R)
    (fun _ => kpLeviJacquet_isExact σ D hn hIJ) (fun _ => b) (fun _ => hb)
    (fun W hW hWne => ⟨(), hdet W hW hWne⟩)
  obtain ⟨k, hk, s, hs⟩ := hlen
  rw [repLength_eq_of_hasSimpleFactors s hs]
  exact_mod_cast (show k ≤ b by simpa using hk)

/-- An irreducible uniform Jacquet module detects irreducibility on the subquotients of
Jacquet restriction of a uniform cuspidal induction. -/
theorem kpUniformJacquet_isIrreducible_of_obj
    (hgeo : KPLeviCuspidalGeometricLemmaStatement.{u}) (hstages : KPLeviParabolicStagesStatement.{u})
    (I J K : Finset (Fin (r - 1))) (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (hd : 0 < d) (hI : ∀ i, (kpRootShape r I).size i = d)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : IsKPStandardCuspidal σ D hn I A)
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (hX : letI := D.topology; SmoothRep.IsSubquotient X
      ((kpLeviJacquet σ D hn hJK).obj ((kpLeviInduction σ D hn (hIJ.trans hJK)).obj A)))
    (hR : letI := D.topology; ((kpLeviJacquet σ D hn hIJ).obj X).IsIrreducible) :
    letI := D.topology
    X.IsIrreducible := by
  let : TopologicalSpace σ.Extension := D.topology
  let R := kpLeviJacquet σ D hn hIJ
  have hRlen := repLength_eq_one_iff.mpr hR
  have hRne : Nontrivial (R.obj X) := repLength_pos_iff.mp (by rw [hRlen]; exact zero_lt_one)
  have hXne : Nontrivial X := not_subsingleton_iff_nontrivial.mp fun h => by
    let : Subsingleton X := h
    exact (not_nontrivial_iff_subsingleton.mpr
      (ExactFunctorIrreducibility.obj_subsingleton R (kpLeviJacquet_isExact σ D hn hIJ) X)) hRne
  have hlen := kpUniformJacquet_repLength_le σ D hn hgeo hstages I J K hIJ hJK hd hI
    A hA X hX 1 hRlen.le
  exact repLength_eq_one_iff.mp (le_antisymm hlen (Order.one_le_iff_pos.mpr (repLength_pos_iff.mpr hXne)))

end Langlands.KazhdanPatterson
