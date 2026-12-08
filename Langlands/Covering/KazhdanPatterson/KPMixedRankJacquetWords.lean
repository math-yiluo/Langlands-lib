import Langlands.Covering.KazhdanPatterson.KPMixedRankJacquetTransport
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCuspidalRefinementRecovery
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCombinatorics

/-! # Interleaving cuspidal words of arbitrary block ranks -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement blockIndex)
open NormalizedTwoCocycle.Extension (projection)
open CuspidalSupport (ConjugatesLevi blockMap)
open CuspidalSupport.TotalConjugatingCount (blockIndex_apply blockMap_bijective conjugatesLevi_iff)
open Langlands.Combinatorics (IsWordInterleaving shuffleWord)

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

/-- Every tensor presentation of an irreducible quotient of the relative
Jacquet module has the indicated weak factor classes, indexed by subblocks. -/
def HasKPRefinedJacquetWord {r : ℕ} (B : BlockShape r) (R : BlockRefinement B)
    (A : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B)
    (letter : (Σ i : Fin B.length, Fin (R i).length) → KPWeakClass hn K H c D ε) : Prop :=
  letI := (D r).topology
  ∀ (α : ∀ k : Fin (B.flatten R).length, KPFamilyRep K H c ε D ((B.flatten R).size k))
    (hα : ∀ k, letI := (D ((B.flatten R).size k)).topology; (α k).obj.IsIrreducible)
    (m : KPShapeComparison (K := K) (H := H) (c := c) (B.flatten R))
    (hC : 0 < (B.flatten R).length)
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (X : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε (B.flatten R)),
    IsGenuineMetaplecticTensorProduct (B.flatten R) n (G r) hn (D r) ε
      (fun k => K ((B.flatten R).size k)) H c m hA (fun k => D ((B.flatten R).size k)) hC α ω X →
    ∀ φ : (refinedCoveredFineJacquetFunctor.{u, u} B R (G r) (D r) hn).obj A.obj ⟶ X.obj,
      φ ≠ 0 → ∀ p : (Σ i : Fin B.length, Fin (R i).length),
        kpWeakClassOf hn K H c D ε (α (B.flattenBlockEquiv R p)) (hα _) = letter p

set_option maxHeartbeats 3500000 in
/-- The weak factor word of a cuspidal conjugate Jacquet quotient interleaves
the prescribed row words. Each row has a prescribed constant cuspidal rank,
and those ranks can differ from row to row. -/
theorem isWordInterleaving_of_refinedJacquetConjugate
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {r : ℕ} (hr : 0 < r) (B C : BlockShape r) (hB : 0 < B.length) (hC : 0 < C.length)
    (R : BlockRefinement B) (q : Fin B.length → ℕ) (hq : ∀ i, 0 < q i)
    (hR : ∀ i j, (R i).size j = q i)
    (π : ∀ i, KPFamilyRep K H c ε D (B.size i))
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hπrank : ∀ i, HasKPWeakCuspidalRank (hn := hn) (hA := hA) (π i) (q i))
    (mB : KPShapeComparison (K := K) (H := H) (c := c) B)
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (A : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B)
    (hAτ : IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε
      (fun i => K (B.size i)) H c mB hA (fun i => D (B.size i)) hB π ω A)
    (β : ∀ j, KPFamilyRep K H c ε D (C.size j))
    (hβ : ∀ j, letI := (D (C.size j)).topology; (β j).obj.IsIrreducible)
    (mC : KPShapeComparison (K := K) (H := H) (c := c) C)
    (ω' : Subgroup.center (G r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε C)
    (hτ : IsGenuineMetaplecticTensorProduct C n (G r) hn (D r) ε
      (fun j => K (C.size j)) H c mC hA (fun j => D (C.size j)) hC β ω' τ)
    (letter : (Σ i : Fin B.length, Fin (R i).length) → KPWeakClass hn K H c D ε)
    (hword : HasKPRefinedJacquetWord (hA := hA) B R A letter)
    (hconj : HasKPRefinedJacquetConjugate (G r) (D r) hn ε B C A τ) :
    IsWordInterleaving (List.ofFn fun i => List.ofFn fun j => letter ⟨i, j⟩)
      (List.ofFn fun j => kpWeakClassOf hn K H c D ε (β j) (hβ j)) := by
  classical
  let _ : TopologicalSpace (G r).Extension := (D r).topology
  obtain ⟨S, w, g, hgP, hg, X, hw, hwLevi, hX, hXc, ⟨eX⟩, φ, hφ⟩ := hconj
  let _ := refinedCoveredInduction_preservesZeroMorphisms B S (G r) (D r) hn
  let adj := refinedCoveredFirstAdjunction B S (G r) (D r) hn
  let ι := adj.homEquiv A.obj X.obj φ
  have hι : ι ≠ 0 := by
    intro hzero
    apply hφ
    apply (adj.homEquiv A.obj X.obj).injective
    change ι = _
    rw [hzero, Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
  have hSR : S = R := eq_refinement_of_refinedCoveredInduction hmap hcochain hr B hB S R q
    hq hR π hπ hπrank mB ω A hAτ X hX hXc ι hι
  subst S
  have hF : 0 < (B.flatten R).length := CuspidalSupport.length_pos_of_pos _ hr
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have : Countable (rootsOfUnity n F) := Finite.to_countable
  obtain ⟨α, ω₀, hα, hXα⟩ := exists_isGenuineMetaplecticTensorProduct_of_isAdmissible
    (B.flatten R) n (G r) hn (D r) ε (fun k => K ((B.flatten R).size k)) H c (hmap r hr _) hA
    (fun k => D ((B.flatten R).size k)) hF X hX
    (leviPreimage_isAdmissible_of_isIrreducible (G r) (D r) hn _ X.obj hX)
  have hαclass := hword α hα (hmap r hr _) hF ω₀ X hXα φ hφ
  let e : Fin C.length ≃ Fin (B.flatten R).length :=
    Equiv.ofBijective (blockMap C (B.flatten R) w) (blockMap_bijective hwLevi)
  have hβclass (j : Fin C.length) :
      kpWeakClassOf hn K H c D ε (β j) (hβ j) =
        kpWeakClassOf hn K H c D ε (α (e j)) (hα _) :=
    kpWeakClassOf_eq_of_conjugate hn K H c D ε hA C (B.flatten R) mC (hmap r hr _) hC hF
      hwLevi g hgP hg β α hβ hα ω' ω₀ τ X hτ hXα eX j
  have he (a : Fin r) : blockIndex C (w.symm a) = e.symm (blockIndex (B.flatten R) a) := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change blockMap C (B.flatten R) w (blockIndex C (w.symm a)) = _
    rw [← blockIndex_apply hwLevi, Equiv.apply_symm_apply]
  let pos := (B.flattenBlockEquiv R).trans e.symm
  have hind (p : Σ i : Fin B.length, Fin (R i).length) :
      blockIndex B ((B.flatten R).index (B.flattenBlockEquiv R p) ⟨0, (B.flatten R).positive _⟩) =
        p.1 := by
    rw [blockIndex_eq_flattenCoarseLabel B R, Geometric.blockIndex_index,
      flattenCoarseLabel_flattenBlockEquiv]
  have hwback : Geometric.IsMinimalRepresentative B C w.symm := ⟨hw.2, hw.1⟩
  have horder (i : Fin B.length) : StrictMono fun j : Fin (R i).length => pos ⟨i, j⟩ := by
    intro j j' hj
    apply Geometric.blockMap_lt_of_same_coarse_block hwback e.symm.toEmbedding he
    · exact (B.flattenBlockEquiv_lt_iff R _ _).mpr (Or.inr ⟨rfl, hj⟩)
    · rw [hind, hind]
  have h := IsWordInterleaving.of_shuffle (fun i => CuspidalSupport.length_pos_of_pos (R i)
    (B.positive i)) pos (Equiv.refl _) horder letter
  have hlist : shuffleWord pos (Equiv.refl _) letter =
      List.ofFn (fun j => kpWeakClassOf hn K H c D ε (β j) (hβ j)) := by
    apply congrArg List.ofFn
    funext j
    change letter (pos.symm j) = _
    have hc := (hαclass (pos.symm j)).symm
    change letter (pos.symm j) = kpWeakClassOf hn K H c D ε
      (α ((B.flattenBlockEquiv R) ((B.flattenBlockEquiv R).symm (e j)))) (hα _) at hc
    rw [Equiv.apply_symm_apply] at hc
    exact hc.trans (hβclass j).symm
  rw [hlist] at h
  exact h

end Langlands.KazhdanPatterson
