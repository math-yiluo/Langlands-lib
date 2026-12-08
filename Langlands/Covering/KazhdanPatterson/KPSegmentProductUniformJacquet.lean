import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorJacquetLengthStatement
import Langlands.Covering.KazhdanPatterson.KPMultisegmentWordRecognition
import Langlands.Covering.KazhdanPatterson.KPSegmentSplitProducts
import Langlands.Covering.KazhdanPatterson.KPTensorUniformJacquetCount

/-! # Uniform Jacquet lengths of products of segment socles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open Geometric (BlockRefinement)
open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

variable (hn hA K H c D ε) in
/-- For a fixed covered family, the composition length of the relative Jacquet module of a
metaplectic tensor of irreducibles is the product of the lengths of its factor Jacquet modules. -/
def KPMetaplecticTensorJacquetLengthFor : Prop :=
  ∀ {r : ℕ} (B : BlockShape r) (hB : 0 < B.length) (S : BlockRefinement B)
    (m : KPShapeComparison (K := K) (H := H) (c := c) B)
    (π : ∀ i : Fin B.length, 𝓡 (B.size i))
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B),
    (∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible) →
    IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε (fun i => K (B.size i)) H c m hA
      (fun i => D (B.size i)) hB π ω τ →
    (letI := (D r).topology;
      repLength ((refinedCoveredFineJacquetFunctor B S (𝒢 r) (D r) hn).obj τ.obj).representation) =
      ∏ i : Fin B.length, (letI := (D (B.size i)).topology;
        repLength ((kpNormalizedJacquet (𝒢 (B.size i)) (D (B.size i)) hn ε (S i)).obj
          (π i)).obj.representation)

/-- The length formula for the Kazhdan–Patterson family supplies its fixed-family instance. -/
theorem KPMetaplecticTensorJacquetLengthStatement.for_family
    (hLength : KPMetaplecticTensorJacquetLengthStatement.{u})
    (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
    (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
    (D' : ∀ s, LocalSplitData (projection
      ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
    (ε' : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    KPMetaplecticTensorJacquetLengthFor hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D' ε' :=
  hLength F n hζ hn hA H hH c hc ψ hψ D' ε'

variable
    (hLength : KPMetaplecticTensorJacquetLengthFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      ((K k).pointwiseMul (determinantTwist H c)) (diagonalUnits t, diagonalUnits v) =
        torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)

omit [NeZero n] in
include hskew hrad hdiag in
set_option maxHeartbeats 800000 in
private theorem socle_innerJacquetTensor {r : ℕ}
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (i : Fin d.shape.length)
    {ωi : Subgroup.center (𝒢 (d.shape.size i)).Extension →* ℂˣ} {πi : 𝓡 (d.shape.size i)}
    (hi : IsKPSegmentSocle hn hA K H c D ε (d.segments i).val ωi πi) :
    IsGenuineMetaplecticTensorProduct (d.cuspidalRefinement i) n
      (𝒢 (d.shape.size i)) hn (D (d.shape.size i)) ε (fun j => K ((d.cuspidalRefinement i).size j)) H c
      (hmap _ (d.shape.positive i) (d.cuspidalRefinement i)) hA
      (fun j => D ((d.cuspidalRefinement i).size j)) (d.segments i).val.length_pos
      (nestedRankRep d.shape d.cuspidalRefinement K H c ε D d.cuspidalFactors i) ωi
      ((kpNormalizedJacquet (𝒢 (d.shape.size i)) (D (d.shape.size i)) hn ε
        (d.cuspidalRefinement i)).obj πi) := by
  let C := d.cuspidalRefinement i
  let m := hmap _ (d.shape.positive i) C
  let T (α : ∀ j : Fin C.length, 𝓡 (C.size j)) : Prop :=
    IsGenuineMetaplecticTensorProduct C n (𝒢 (d.shape.size i)) hn (D (d.shape.size i)) ε
      (fun j => K (C.size j)) H c m hA (fun j => D (C.size j)) (d.segments i).val.length_pos α ωi
      ((kpNormalizedJacquet (𝒢 (d.shape.size i)) (D (d.shape.size i)) hn ε C).obj πi)
  have h : T (d.segments i).val.factors :=
    KPCuspidalSegment.isGenuineMetaplecticTensorProduct_socleJacquet
      (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)
      hskew hrad hdiag hmap (d.segments i) ωi πi hi m
  exact Eq.mpr (congrArg T (d.nestedRankRep_cuspidalFamily i)) h

omit [NeZero n] in
include hLength hskew hrad hdiag hcochain in
set_option maxHeartbeats 1500000 in
/-- The full uniform Jacquet module of an ordered product of segment socles has length
counted by the whole-target-block representatives. This applies when the segments have a
common base rank. -/
theorem KPMultisegmentOrdering.repLength_uniformJacquet_of_isSocleProduct
    {r q : ℕ} (hr : 0 < r) (hq : 0 < q) (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (hRank : ∀ i, (d.segments i).val.rank = q)
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ} {P : 𝓡 r} (hP : d.IsSocleProduct ω P) :
    letI := (D r).topology
    repLength ((kpNormalizedJacquet (𝒢 r) (D r) hn ε d.cuspidalShape).obj P).obj.representation =
      (Nat.card (KPWholeTargetRepresentatives (BlockShape.leviRootSubsetEquiv r d.cuspidalShape)
        (BlockShape.leviRootSubsetEquiv r d.shape) Finset.univ) : ℕ∞) := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  obtain ⟨hl, π, hπ, m, τ, hτ, ⟨eP⟩⟩ | ⟨h0, _⟩ := hP
  swap
  · exfalso
    have : IsEmpty (Fin d.shape.length) := by
      change IsEmpty (Fin d.length)
      rw [h0]
      infer_instance
    have h := d.shape.sum_eq
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact hr.ne' h.symm
  have hτ' := (isGenuineMetaplecticTensorProduct_iff_of_comparison (e := n) (he := hn)
    (hexp := hA) (hB := hl) (m := m) (m' := hmap r hr d.shape) (π := π) (ω := ω)
    (τ := τ)).mp hτ
  let S := d.cuspidalRefinement
  have hS (i : Fin d.shape.length) : 0 < (S i).length := (d.segments i).val.length_pos
  have hC : 0 < (d.shape.flatten S).length := d.cuspidalShape_length_pos hl
  choose ωᵢ hωᵢ using hπ
  have hπirr (i : Fin d.shape.length) : letI := (D (d.shape.size i)).topology;
      (π i).obj.IsIrreducible := IsKPSegmentSocle.isIrreducible (hωᵢ i)
  have hInner (i : Fin d.shape.length) :=
    socle_innerJacquetTensor hskew hrad hdiag hmap d i (hωᵢ i)
  have hRange := KPRefinementCuspidalRange.of_tensor (hn := hn) (hA := hA) (B := d.shape) (S := S)
    hl hS hC (hcochain r hr d.shape) (fun i => hcochain _ (d.shape.positive i) (S i))
    (hcochain r hr _) hπirr hτ' (α := d.cuspidalFactors) d.cuspidalFamily_isKPQuasicuspidal ωᵢ hInner
  have hR : ((refinedCoveredFineJacquetFunctor d.shape S (𝒢 r) (D r) hn).obj τ.obj).IsIrreducible := by
    apply repLength_eq_one_iff.mp
    refine (hLength d.shape hl S _ π ω τ hπirr hτ').trans ?_
    exact Finset.prod_eq_one fun i _ => repLength_eq_one_iff.mpr (hInner i).1
  have hCu (i : Fin (d.shape.flatten S).length) : (d.shape.flatten S).size i = q :=
    hRank (d.cuspidalIndex i).1
  let J := kpNormalizedJacquet (𝒢 r) (D r) hn ε d.cuspidalShape
  let eJ := (ObjectProperty.ι _).mapIso (J.mapIso eP)
  exact (repLength_congr (SmoothRep.equivOfIso eJ)).trans
    (hRange.repLength_uniformJacquet_induction (𝒢 r) (D r) hn ε hq hCu τ hR)

private theorem size_at_two_block_index {r : ℕ} {B C : BlockShape r} (h : B = C)
    (hB : B.length = 2) (hC : C.length = 2) (i : Fin 2) :
    B.size (Fin.cast hB.symm i) = C.size (Fin.cast hC.symm i) := by
  cases h
  rfl

omit [NeZero n] in
include hLength hskew hrad hdiag hcochain in
set_option maxHeartbeats 1200000 in
/-- For two segment socles of lengths `a` and `b` and common base rank `q`, the uniform
Jacquet length of their ordered product is `choose (a + b) a`. -/
theorem KPMultisegmentOrdering.repLength_uniformJacquet_of_two_socles
    {a b q : ℕ} (hr : 0 < (a + b) * q) (hq : 0 < q)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε ((a + b) * q))
    (hRank : ∀ i, (d.segments i).val.rank = q)
    (h₂ : d.shape.length = 2) (h₀ : d.shape.size (Fin.cast h₂.symm 0) = a * q)
    (h₁ : d.shape.size (Fin.cast h₂.symm 1) = b * q)
    {ω : Subgroup.center (𝒢 ((a + b) * q)).Extension →* ℂˣ}
    {P : 𝓡 ((a + b) * q)} (hP : d.IsSocleProduct ω P) :
    letI := (D ((a + b) * q)).topology
    repLength ((kpNormalizedJacquet (𝒢 ((a + b) * q)) (D ((a + b) * q)) hn ε
      (BlockShape.uniform (a + b) q hq)).obj P).obj.representation = ((a + b).choose a : ℕ∞) := by
  let _ : TopologicalSpace (𝒢 ((a + b) * q)).Extension := (D ((a + b) * q)).topology
  have hshape : d.cuspidalShape = BlockShape.uniform (a + b) q hq :=
    Classification.SegmentSocleJacquetReduction.eq_uniform_of_size_eq hq d.cuspidalShape
      (fun i => hRank (d.cuspidalIndex i).1)
  let I := BlockShape.leviRootSubsetEquiv ((a + b) * q) d.cuspidalShape
  let J := BlockShape.leviRootSubsetEquiv ((a + b) * q) d.shape
  have hi : kpRootShape ((a + b) * q) I = BlockShape.uniform (a + b) q hq :=
    (kpRootShape_leviRootSubsetEquiv _ _).trans hshape
  have hj : kpRootShape ((a + b) * q) J = d.shape := kpRootShape_leviRootSubsetEquiv _ _
  have hJ₂ : (kpRootShape ((a + b) * q) J).length = 2 := (congrArg BlockShape.length hj).trans h₂
  have hJ₀ := (size_at_two_block_index hj hJ₂ h₂ 0).trans h₀
  have hJ₁ := (size_at_two_block_index hj hJ₂ h₂ 1).trans h₁
  have hc := card_kpWholeTargetRepresentatives_two_blocks hq hi hJ₂ hJ₀ hJ₁
  rw [← hshape]
  exact (d.repLength_uniformJacquet_of_isSocleProduct hLength hskew hrad hdiag hmap hcochain
    hr hq hRank hP).trans (congrArg (fun k : ℕ => (k : ℕ∞)) hc)

end Langlands.KazhdanPatterson
