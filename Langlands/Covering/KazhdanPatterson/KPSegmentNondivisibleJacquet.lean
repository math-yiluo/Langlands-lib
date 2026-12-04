import Langlands.Covering.KazhdanPatterson.CoverLeviBlockDivisibility
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorCuspidality
import Langlands.Covering.KazhdanPatterson.KPStandardLeviCuspidality
import Langlands.Covering.KazhdanPatterson.KPSegmentJacquetStatement
import Langlands.Covering.KazhdanPatterson.CoverLeviFunctorBasics
import Langlands.Representation.Classification.SegmentHeadSupportGeneric
import Langlands.Representation.Filtration.ExactSmoothSubquotients
import Langlands.Representation.Filtration.SubsingletonProof

/-! # Vanishing of segment Jacquet modules at nondivisible cuts -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open Aubert.General

attribute [local instance] trivialCoefficientAction

universe u

section Induction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n d : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The cuspidal geometric lemma gives a zero Jacquet module if a target block size is not
multiple of a common divisor of the source block sizes. -/
theorem kpLeviJacquetInduction_subsingleton_of_not_dvd
    (I J : Finset (Fin (r - 1)))
    (hI : ∀ i, d ∣ (kpRootShape r I).size i) (hJ : ∃ k, ¬ d ∣ (kpRootShape r J).size k)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : IsKPStandardCuspidal σ D hn I A) :
    letI := D.topology
    Subsingleton ((kpLeviJacquet σ D hn (Finset.subset_univ J)).obj
      ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj A)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨k, hk⟩ := hJ
  have hno {J' : Finset (Fin (r - 1))} (hJ' : J' ⊆ J) {g : σ.Extension}
      (hg : KPWeylAssociate σ I J' g)
      (hconj : ∀ x : σ.Extension, x ∈ kpStandardLevi σ J' ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I) :
      False := by
    obtain ⟨w, hw⟩ := hg
    exact hk (dvd_size_of_permutation_levi_inclusion σ (kpRootShape r I) (kpRootShape r J) w g hw
      (fun x hx => kpStandardLevi_mono σ hJ' ((hconj x).mpr hx)) hI k)
  obtain ⟨l, s, full, g, hfull, hproper, _, _⟩ := kpLeviCuspidalGeometricLemma F r n σ D hn I J Finset.univ
    (Finset.subset_univ I) (Finset.subset_univ J) A hA
  apply objectRepFiltrationSubsingleton ℂ _ _ l s
  intro j
  by_cases h : j ∈ full
  · obtain ⟨_, hg, hconj, _⟩ := hfull j h
    exact (hno (Finset.Subset.rfl) hg hconj).elim
  · obtain hs | ⟨J', hJ', _, _, hg, hconj, _⟩ := hproper j h
    · exact hs
    · exact (hno hJ'.subset hg hconj).elim

/-- Vanishing under the block-size criterion passes to every actual subquotient of normalized
induction of a quasicuspidal representation of a covered Levi. -/
theorem kpNormalizedJacquet_subquotient_subsingleton_of_not_dvd
    (B C : BlockShape r)
    (hB : ∀ i, d ∣ B.size i) (hC : ∃ j, ¬ d ∣ C.size j)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (V : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (hA : letI := D.topology; IsKPLeviQuasicuspidal σ D hn B A.obj.representation)
    (hV : letI := D.topology;
      SmoothRep.IsSubquotient V.obj ((kpNormalizedInduction σ D hn ε B).obj A).obj) :
    letI := D.topology
    Subsingleton ((kpNormalizedJacquet σ D hn ε C).obj V).obj := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let I := BlockShape.leviRootSubsetEquiv r B
  let J := BlockShape.leviRootSubsetEquiv r C
  have hI : kpRootShape r I = B := kpRootShape_leviRootSubsetEquiv r B
  have hJ : kpRootShape r J = C := kpRootShape_leviRootSubsetEquiv r C
  let X := (kpNormalizedInduction σ D hn ε B).obj A
  let A' := SmoothRep.pullback (kpShapeLeviEquiv σ D I hI) A.obj
  have hA' : IsKPStandardCuspidal σ D hn I A' := isKPStandardCuspidal_of_shape σ D hn I hI A.obj hA
  have hB' : ∀ i, d ∣ (kpRootShape r I).size i := by rwa [hI]
  have hC' : ∃ j, ¬ d ∣ (kpRootShape r J).size j := by rwa [hJ]
  have h0 := kpLeviJacquetInduction_subsingleton_of_not_dvd σ D hn I J hB' hC' A' hA'
  let eV := kpNormalizedJacquetShapeIso σ D hn ε J hJ V
  let eX := kpNormalizedInductionShapeIso σ D hn ε I hI A
  let R := kpLeviJacquet σ D hn (Finset.subset_univ J)
  have hExact := kpLeviJacquet_mapsShortExactIntertwiners σ D hn (Finset.subset_univ J)
    ((kpLeviParabolicGeometry F r n σ D hn).2.1 J Finset.univ (Finset.subset_univ J))
  have hV' := (hV.pullback (kpWholeLeviEquiv σ D)).of_iso_right eX
  have hRV := Classification.SegmentHeadSupport.subsingleton_of_isSubquotient
    (ExactSmoothTransport.map_isSubquotient R hExact hV') h0
  let : Subsingleton (R.obj (SmoothRep.pullback (kpWholeLeviEquiv σ D) V.obj)) := hRV
  exact (SmoothRep.equivOfIso eV).toLinearEquiv.injective.subsingleton

end Induction

section Segment

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

/-- The two-block shape obtained by cutting a segment of degree `Δ.degree` at rank `l`. -/
def KPSegment.rankCutShape {σ : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
    {D' : ∀ s, LocalSplitData (projection (σ s))}
    {ε' : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    (Δ' : KPSegment.{u, u, u} σ D' ε') (l : ℕ) (hl : 0 < l) (hld : l < Δ'.degree) :
    BlockShape Δ'.degree :=
  BlockShape.ofPair l (Δ'.degree - l) hl (Nat.sub_pos_of_lt hld) (Nat.add_sub_cancel' hld.le)

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

variable (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)

set_option maxHeartbeats 1500000 in
/-- The normalized Jacquet modules of the two supplied segment constituents vanish along a
proper two-block cut whose first block size is not divisible by the base rank. -/
theorem kpSegmentJacquet_subsingleton_of_not_dvd
    (hΔ : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation)
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (Z L : KPGenuineSmoothRep.{u, u} (G Δ.degree) (D Δ.degree).topology ε)
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z)
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L)
    (l : ℕ) (hl : 0 < l) (hld : l < Δ.degree) (hd : ¬ Δ.rank ∣ l) :
    letI := (D Δ.degree).topology
    let C := Δ.rankCutShape l hl hld
    Subsingleton ((kpNormalizedJacquet (G Δ.degree) (D Δ.degree) hn ε C).obj Z).obj ∧
      Subsingleton ((kpNormalizedJacquet (G Δ.degree) (D Δ.degree) hn ε C).obj L).obj := by
  let : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
  let C := Δ.rankCutShape l hl hld
  have hB : ∀ i, Δ.rank ∣ Δ.shape.size i := fun _ => dvd_refl _
  have hC : ∃ j, ¬ Δ.rank ∣ C.size j := ⟨(0 : Fin 2), hd⟩
  have hvanish
      (m : NormalizedTwoCocycle.MapData (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
        (G Δ.degree) (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
      (A : KPGenuineLeviSmoothRep.{u, u} (G Δ.degree) (D Δ.degree).topology ε Δ.shape)
      (hA' : IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
        (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos Δ.factors ω A)
      (V : KPGenuineSmoothRep.{u, u} (G Δ.degree) (D Δ.degree).topology ε)
      (hV : SmoothRep.IsSubquotient V.obj
        ((kpNormalizedInduction (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj A).obj) :
      Subsingleton ((kpNormalizedJacquet (G Δ.degree) (D Δ.degree) hn ε C).obj V).obj := by
    have hc := kpMetaplecticTensor_quasicuspidal hn Δ.shape (G Δ.degree) (D Δ.degree)
      (fun i => K (Δ.shape.size i)) H c m (fun i => D (Δ.shape.size i)) ε hA Δ.length_pos
      Δ.factors ω A hA' (KPSegment.factors_quasicuspidal hn Δ hΔ)
    exact kpNormalizedJacquet_subquotient_subsingleton_of_not_dvd
      (G Δ.degree) (D Δ.degree) hn Δ.shape C hB hC ε A V hc hV
  refine ⟨?_, ?_⟩
  · obtain ⟨m, A, h, _, j, hj, _⟩ := hZ
    apply hvanish m A h Z
    exact SmoothRep.isSubquotient_iff_exists.mpr
      ⟨Z.obj, SmoothRep.ofHom j, 𝟙 Z.obj, hj, Function.surjective_id⟩
  · obtain ⟨m, A, h, _, q, hq, _⟩ := hL
    apply hvanish m A h L
    let X := ((kpNormalizedInduction (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj A).obj
    exact SmoothRep.isSubquotient_iff_exists.mpr
      ⟨X, 𝟙 X, SmoothRep.ofHom q, Function.injective_id, hq⟩

end Segment

end Langlands.KazhdanPatterson
