import Langlands.Covering.KazhdanPatterson.KPRefinedInductionWeakSupport
import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupportUnique
import Langlands.Covering.KazhdanPatterson.KPSegmentCosocleHeadSupport
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCuspidalRefinement
import Langlands.Covering.KazhdanPatterson.KPMultisegmentJacquetWords
import Langlands.Covering.KazhdanPatterson.KPJacquetFiniteLength

/-! # Recovery of a cuspidal refinement from a relative induction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
    (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

/-- Every class in every weak cuspidal support of `X` has rank `q`. -/
def HasKPWeakCuspidalRank {r : ℕ} (X : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (q : ℕ) : Prop :=
  ∀ T : Multiset (KPWeakClass hn K H c D ε), IsKPWeakCuspidalSupport hn hA K H c D ε X T →
    ∀ x ∈ T, x.1 = q

/-- All members of the weak cuspidal support of a segment socle have the rank of the
segment's base. The signed segment formulation also applies to a reversed segment. -/
theorem IsKPSegmentSocle.hasKPWeakCuspidalRank
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (Δ : KPSegment.{u, u, u} G D ε)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hquasi : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation)
    {ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} (G Δ.degree) (D Δ.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z) :
    HasKPWeakCuspidalRank (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)
      Z Δ.rank := by
  intro T hT x hx
  rw [hZ.isKPWeakCuspidalSupport_eq_of_quasicuspidal_base hfac Δ hbase hquasi hT] at hx
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx
  rfl

set_option maxHeartbeats 1500000 in
/-- A cuspidal relative induction recovers a refinement whose subblocks in each coarse
block have the single rank of the weak cuspidal support of that block factor. -/
theorem eq_refinement_of_refinedCoveredInduction
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {r : ℕ} (hr : 0 < r) (B : BlockShape r) (hB : 0 < B.length)
    (S R : BlockRefinement B) (q : Fin B.length → ℕ) (hq : ∀ i, 0 < q i)
    (hR : ∀ i j, (R i).size j = q i)
    (π : ∀ i, KPGenuineSmoothRep.{u, u} (G (B.size i)) (D (B.size i)).topology ε)
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hπrank : ∀ i, HasKPWeakCuspidalRank (hn := hn) (hA := hA)
      (K := K) (H := H) (c := c) (D := D) (ε := ε) (π i) (q i))
    (m : KPShapeComparison (K := K) (H := H) (c := c) B)
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε
      (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ)
    (X : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε (B.flatten S))
    (hX : letI := (D r).topology; X.obj.IsIrreducible)
    (hXc : letI := (D r).topology;
      IsKPLeviQuasicuspidal (G r) (D r) hn (B.flatten S) X.obj.representation)
    (f : letI := (D r).topology;
      τ.obj ⟶ (refinedCoveredInductionFunctor B S (G r) (D r) hn).obj X.obj)
    (hf : f ≠ 0) : S = R := by
  let _ : TopologicalSpace (G r).Extension := (D r).topology
  have hS : ∀ i, 0 < (S i).length := fun i =>
    CuspidalSupport.length_pos_of_pos (S i) (B.positive i)
  have hC : 0 < (B.flatten S).length := CuspidalSupport.length_pos_of_pos _ hr
  have hτ' := (isGenuineMetaplecticTensorProduct_iff_of_comparison (e := n) (he := hn)
    (hexp := hA) (hB := hB) (m := m) (m' := hmap r hr B) (π := π) (ω := ω) (τ := τ)).mp hτ
  have hY (i : Fin B.length) : letI := (D (B.size i)).topology
      ((kpNormalizedJacquet (G (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i)).obj.HasFiniteLength :=
    kpNormalizedJacquet_hasFiniteLength_of_isIrreducible _ (D (B.size i)) hn ε (S i) (π i) (hπ i)
  have hadm (i : Fin B.length) := leviPreimage_isAdmissible_of_isIrreducible
    (G (B.size i)) (D (B.size i)) hn (S i)
  have hXa := leviPreimage_isAdmissible_of_isIrreducible (G r) (D r) hn (B.flatten S) X.obj hX
  obtain ⟨α, hα, _, _, hsupport⟩ := isKPWeakCuspidalSupport_of_refinedCoveredInduction
    B S K hn H c ε D (hmap r hr B) hB π τ
    (fun i => hmap _ (B.positive i) (S i)) (hmap _ hr (B.flatten S)) hS hC
    (hcochain r hr B) (fun i => hcochain _ (B.positive i) (S i)) (hcochain _ hr _) ω hτ'
    hπ hY hadm X hX hXa hXc f hf
  have hsize (i : Fin B.length) (j : Fin (S i).length) : (S i).size j = q i :=
    hπrank i _ (hsupport i) (kpWeakClassOf hn K H c D ε
      (nestedRankRep B S K H c ε D α i j) (isIrreducible_nestedRankRep B S K H c ε D α hα i j))
      (Multiset.mem_map.mpr ⟨j, show j ∈ (Finset.univ : Finset (Fin (S i).length)) from
        Finset.mem_univ j, rfl⟩)
  exact funext fun i => Classification.SegmentSocleJacquetReduction.blockShape_eq_of_size_eq
    (hq i) (S i) (R i) (hsize i) (hR i)

end Langlands.KazhdanPatterson
