import Langlands.Covering.KazhdanPatterson.KPMultisegmentWordRecognition
import Langlands.Covering.KazhdanPatterson.KPSegmentJacquetProof

/-! # Cuspidal Jacquet words of a product of segment heads -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open Geometric (BlockRefinement blockIndex)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Combinatorics (IsWordInterleaving)

attribute [local instance] trivialCoefficientAction

universe u

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- Members of heterogeneously equal families on equal shapes agree at matching positions. -/
private theorem heq_apply_of_shape_eq' {s : ℕ} {C U : BlockShape s} (h : C = U)
    {α : ∀ k : Fin C.length, KPFamilyRep K H c ε D (C.size k)}
    {β : ∀ k : Fin U.length, KPFamilyRep K H c ε D (U.size k)} (hαβ : HEq α β)
    (k : Fin C.length) : HEq (α k) (β (Fin.cast (congrArg BlockShape.length h) k)) := by
  subst h
  obtain rfl := eq_of_heq hαβ
  rfl

/-- The first coordinate of a block does not change along an equality of shapes. -/
private theorem index_zero_of_shape_eq' {s : ℕ} {C U : BlockShape s} (h : C = U)
    (k : Fin C.length) :
    U.index (Fin.cast (congrArg BlockShape.length h) k) ⟨0, U.positive _⟩ =
      C.index k ⟨0, C.positive k⟩ := by
  subst h
  rfl

variable (hn hA K H c D ε) in
/-- Every head `L(Δ)_ω` of a cuspidal segment `Δ` is a socle `Z(Δ.reverse)_ω` of the reversed
segment (`KPSegment.reverse`), whose members are those of `Δ` in decreasing order. -/
def KPHeadIsReversedSocle : Prop :=
  ∀ (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ)
    (L : KPGenuineSmoothRep.{u, u} (𝒢 Δ.val.degree) (D Δ.val.degree).topology ε),
    IsKPSegmentHead hn hA K H c D ε Δ.val ω L →
      IsKPSegmentSocle hn hA K H c D ε Δ.val.reverse ω L

namespace KPCuspidalSegment

/-- The word `[ρ ν_ρ ^ b], …, [ρ ν_ρ ^ a]` of weak classes of the members of a cuspidal
segment, in decreasing order. -/
def weakWordDown (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    List (KPWeakClass hn K H c D ε) :=
  List.ofFn fun i : Fin Δ.val.length => Δ.memberWeakClass (Δ.val.length - 1 - i)

set_option maxHeartbeats 4000000 in
/-- The full-word formula (Kaplan–Lapid–Zou, Proposition 7.2) for the head of a cuspidal
segment: the normalized Jacquet module of `L(Δ)_ω` along the cuspidal shape of `Δ` is the
metaplectic tensor product of the members of `Δ` in decreasing order, for every comparison
`m'`. -/
theorem isGenuineMetaplecticTensorProduct_headJacquet
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ)
    (L : KPGenuineSmoothRep.{u, u} (𝒢 Δ.val.degree) (D Δ.val.degree).topology ε)
    (hL : IsKPSegmentHead hn hA K H c D ε Δ.val ω L)
    (m' : KPShapeComparison (K := K) (H := H) (c := c) Δ.val.shape) :
    IsGenuineMetaplecticTensorProduct Δ.val.shape n (𝒢 Δ.val.degree) hn (D Δ.val.degree) ε
      (fun i => K (Δ.val.shape.size i)) H c m' hA (fun i => D (Δ.val.shape.size i))
      Δ.val.length_pos Δ.val.factorsDown ω
      (letI := (D Δ.val.degree).topology
       (kpNormalizedJacquet (𝒢 Δ.val.degree) (D Δ.val.degree) hn ε Δ.val.shape).obj L) := by
  have : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  have hZ := hrev Δ ω L hL
  obtain ⟨Δ₀, ⟨hbase, hquasi⟩, hexpo⟩ := Δ
  have h := Δ₀.reverse.socle_fullWord hn hA K H c D ε hskew hrad hdiag hmap hbase hquasi
    Δ₀.exponent hexpo (Or.inr rfl) ω L hZ m'
  rw [Δ₀.reverse_factors] at h
  exact h

end KPCuspidalSegment

namespace KPMultisegmentOrdering

/-- The decreasing words of the segments of an ordering, in the order of the ordering. -/
def headSegmentWords {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    List (List (KPWeakClass hn K H c D ε)) :=
  List.ofFn fun i => (d.segments i).weakWordDown

set_option maxHeartbeats 4000000 in
/-- **Cuspidal words of the refined Jacquet module of a product of segment heads.** Let `τB` be
a metaplectic tensor product of heads `L(Δᵢ)` on the shape of an ordering `d`, and let `X` be a
metaplectic tensor product of irreducible `α k` on the cuspidal shape of `d`. If the refined
Jacquet module of `τB` along the cuspidal refinement has a nonzero morphism to `X`, then the
member of `α` at the position of the `j`-th subblock of the block `i` is weakly equivalent to
the member of `Δᵢ` at the position `ℓᵢ - 1 - j`, where `ℓᵢ` is the length of `Δᵢ`. -/
theorem weakClass_eq_memberWeakClass_of_refinedJacquet_head
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (hpos : 0 < d.length)
    (πs : ∀ i : Fin d.length,
      KPGenuineSmoothRep.{u, u} (𝒢 (d.shape.size i)) (D (d.shape.size i)).topology ε)
    (hπs : ∀ i, ∃ ωᵢ, IsKPSegmentHead hn hA K H c D ε (d.segments i).val ωᵢ (πs i))
    (mB : KPShapeComparison (K := K) (H := H) (c := c) d.shape)
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τB : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε d.shape)
    (hτB : IsGenuineMetaplecticTensorProduct d.shape n (𝒢 r) hn (D r) ε
      (fun i => K (d.shape.size i)) H c mB hA (fun i => D (d.shape.size i)) hpos πs ω τB)
    (α : ∀ k : Fin (d.shape.flatten d.cuspidalRefinement).length,
      KPFamilyRep K H c ε D ((d.shape.flatten d.cuspidalRefinement).size k))
    (hα : ∀ k, letI := (D ((d.shape.flatten d.cuspidalRefinement).size k)).topology
      (α k).obj.IsIrreducible)
    (mC : KPShapeComparison (K := K) (H := H) (c := c) (d.shape.flatten d.cuspidalRefinement))
    (hCpos : 0 < (d.shape.flatten d.cuspidalRefinement).length)
    (ωX : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (X : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε
      (d.shape.flatten d.cuspidalRefinement))
    (hX : IsGenuineMetaplecticTensorProduct (d.shape.flatten d.cuspidalRefinement) n (𝒢 r) hn
      (D r) ε (fun k => K ((d.shape.flatten d.cuspidalRefinement).size k)) H c mC hA
      (fun k => D ((d.shape.flatten d.cuspidalRefinement).size k)) hCpos α ωX X)
    (φ : letI := (D r).topology
      (refinedCoveredFineJacquetFunctor.{u, u} d.shape d.cuspidalRefinement (𝒢 r) (D r) hn).obj
        τB.obj ⟶ X.obj)
    (hφ : φ ≠ 0) (i : Fin d.length) (j : Fin (d.segments i).val.length) :
    kpWeakClassOf hn K H c D ε (α (d.shape.flattenBlockEquiv d.cuspidalRefinement ⟨i, j⟩))
      (hα _) = (d.segments i).memberWeakClass ((d.segments i).val.length - 1 - j) := by
  classical
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  have hr : 0 < r := by
    rw [← d.shape.sum_eq]
    exact Finset.sum_pos (fun i _ => d.shape.positive i) ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  have hS : ∀ i, 0 < (d.cuspidalRefinement i).length := fun i => (d.segments i).val.length_pos
  have hτB' := (isGenuineMetaplecticTensorProduct_iff_of_comparison (e := n) (he := hn)
    (hexp := hA) (hB := hpos) (m := mB) (m' := hmap r hr d.shape) (π := πs) (ω := ω)
    (τ := τB)).mp hτB
  have hY : ∀ i, letI := (D (d.shape.size i)).topology
      ((kpNormalizedJacquet (𝒢 (d.shape.size i)) (D (d.shape.size i)) hn ε
        (d.cuspidalRefinement i)).obj (πs i)).obj.HasFiniteLength := by
    intro i
    let _ : TopologicalSpace (𝒢 (d.shape.size i)).Extension := (D (d.shape.size i)).topology
    obtain ⟨ωᵢ, hωᵢ⟩ := hπs i
    exact SmoothRep.hasFiniteLength_of_isIrreducible
      (KPCuspidalSegment.isGenuineMetaplecticTensorProduct_headJacquet hrev hskew hrad hdiag hmap
        (d.segments i) ωᵢ (πs i) hωᵢ (hmap _ (d.shape.positive i) (d.cuspidalRefinement i))).1
  have hadm : ∀ i, letI := (D (d.shape.size i)).topology
      ∀ Z : SmoothRep.{0, u, u} ℂ (leviPreimage (d.cuspidalRefinement i) (𝒢 (d.shape.size i))),
        Z.IsIrreducible → Z.IsAdmissible := fun i =>
    leviPreimage_isAdmissible_of_isIrreducible (𝒢 (d.shape.size i)) (D (d.shape.size i)) hn
      (d.cuspidalRefinement i)
  have hXa : X.obj.IsAdmissible :=
    leviPreimage_isAdmissible_of_isIrreducible (𝒢 r) (D r) hn _ X.obj hX.1
  obtain ⟨α', ω₀, Z, ωᵢ, hα', hXα', hZ⟩ :=
    exists_isGenuineMetaplecticTensorProduct_of_refinedCoveredJacquet_quotient d.shape
      d.cuspidalRefinement K hn H c ε D (hmap r hr d.shape) hpos πs τB
      (fun i => hmap _ (d.shape.positive i) (d.cuspidalRefinement i)) (hmap r hr _) hS hCpos
      (hcochain r hr d.shape) (fun i => hcochain _ (d.shape.positive i) (d.cuspidalRefinement i))
      (hcochain r hr _) ω hτB' hY hadm X hX.1 hXa φ hφ
  -- the block `i`: the Jacquet module of `L(Δᵢ)` is irreducible, so it is `Z i`
  let _ : TopologicalSpace (𝒢 (d.shape.size i)).Extension := (D (d.shape.size i)).topology
  let _ : TopologicalSpace (𝒢 (d.segments i).val.degree).Extension :=
    (D (d.segments i).val.degree).topology
  obtain ⟨ωi, hωi⟩ := hπs i
  have hYmtp := KPCuspidalSegment.isGenuineMetaplecticTensorProduct_headJacquet hrev hskew hrad
    hdiag hmap (d.segments i) ωi (πs i) hωi (hmap _ (d.shape.positive i) (d.cuspidalRefinement i))
  obtain ⟨hZsub, hZmtp⟩ := hZ i
  obtain ⟨e⟩ := CuspidalInductionConstituent.nonempty_equiv_of_isSubquotient hYmtp.1 hZmtp.1
    (SmoothRep.isSubquotient_iff_representation.mp hZsub)
  have hZmtp' := IsGenuineMetaplecticTensorProduct.of_iso
    (i := ObjectProperty.isoMk _ (SmoothRep.mkIso e)) (h := hZmtp)
  have hcls := hfac (d.cuspidalRefinement i) (hS i) _ _
    (nestedRankRep d.shape d.cuspidalRefinement K H c ε D α' i) (d.segments i).val.factorsDown
    (fun j => isIrreducible_nestedRankRep _ _ K H c ε D α' hα' i j)
    (fun j => (d.segments i).val.member_isIrreducible _ (d.segments i).property.1.1)
    (ωᵢ i) ωi _ hZmtp' hYmtp j
  -- the two families on the cuspidal shape
  have hX' := hfac _ hCpos mC (hmap r hr _) α α' hα hα' ωX ω₀ X hX hXα'
    (d.shape.flattenBlockEquiv d.cuspidalRefinement ⟨i, j⟩)
  exact hX'.trans ((kpWeakClassOf_congr
    (d.shape.flatten_size_flattenBlockEquiv d.cuspidalRefinement ⟨i, j⟩)
    (nestedRankRep_heq d.shape d.cuspidalRefinement K H c ε D α' i j).symm (hα' _)
    (isIrreducible_nestedRankRep _ _ K H c ε D α' hα' i j)).trans hcls)

set_option maxHeartbeats 4000000 in
/-- **Cuspidal Jacquet words of a product of segment heads are interleavings.** Let `d` be an
ordering of a multisegment whose segments all have cuspidal rank `d₀`, and let `P` be the
product `L(Δ₁) × ⋯ × L(Δₖ)` along `d` for the central character `ω`. If the normalized Jacquet
module of `P` along the uniform shape `(d₀, …, d₀)` has a nonzero morphism to a metaplectic
tensor product of irreducible quasicuspidal `π 0, …, π (N - 1)`, then the word of weak classes
`[π 0], …, [π (N - 1)]` interleaves the decreasing segment words `[ρ ν_ρ ^ b], …, [ρ ν_ρ ^ a]` in
the order of `d`. -/
theorem cuspidalJacquetWord_isWordInterleaving_head
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {N d₀ : ℕ} (hd : 0 < d₀) (hN : 0 < N)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε (N * d₀))
    (hrank : ∀ i, (d.segments i).val.rank = d₀)
    (ω : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hP : d.IsCosocleProduct ω P)
    (m : KPShapeComparison (K := K) (H := H) (c := c) (BlockShape.uniform N d₀ hd))
    (ω' : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (π : ∀ i : Fin (BlockShape.uniform N d₀ hd).length,
      KPGenuineSmoothRep.{u, u} (𝒢 ((BlockShape.uniform N d₀ hd).size i))
        (D ((BlockShape.uniform N d₀ hd).size i)).topology ε)
    (hπ : ∀ i, letI := (D ((BlockShape.uniform N d₀ hd).size i)).topology
      (π i).obj.IsIrreducible)
    (hπq : ∀ i, letI := (D ((BlockShape.uniform N d₀ hd).size i)).topology
      IsKPQuasicuspidal (𝒢 ((BlockShape.uniform N d₀ hd).size i))
        (D ((BlockShape.uniform N d₀ hd).size i)) hn (π i).obj.representation)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε
      (BlockShape.uniform N d₀ hd))
    (hτ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform N d₀ hd) n (𝒢 (N * d₀)) hn
      (D (N * d₀)) ε (fun i => K ((BlockShape.uniform N d₀ hd).size i)) H c m hA
      (fun i => D ((BlockShape.uniform N d₀ hd).size i)) hN π ω' τ)
    (f : letI := (D (N * d₀)).topology
      ((kpNormalizedJacquet (𝒢 (N * d₀)) (D (N * d₀)) hn ε (BlockShape.uniform N d₀ hd)).obj
        P).obj ⟶ τ.obj)
    (hf : f ≠ 0) :
    IsWordInterleaving d.headSegmentWords
      (List.ofFn fun i => kpWeakClassOf hn K H c D ε (π i) (hπ i)) := by
  classical
  have hr : 0 < N * d₀ := Nat.mul_pos hN hd
  obtain ⟨hpos, πs, hπs, mB, τB, hτB, ⟨eP⟩⟩ | ⟨h0, -⟩ := hP
  swap
  · exfalso
    have : IsEmpty (Fin d.shape.length) := by
      change IsEmpty (Fin d.length)
      rw [h0]
      infer_instance
    have h := d.shape.sum_eq
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact hr.ne' h.symm
  have hsizeC : ∀ k, (d.shape.flatten d.cuspidalRefinement).size k = d₀ := by
    intro k
    obtain ⟨q, rfl⟩ := (d.shape.flattenBlockEquiv d.cuspidalRefinement).surjective k
    rw [d.shape.flatten_size_flattenBlockEquiv d.cuspidalRefinement q]
    exact hrank q.1
  have hCU : d.shape.flatten d.cuspidalRefinement = BlockShape.uniform N d₀ hd :=
    Classification.SegmentSocleJacquetReduction.eq_uniform_of_size_eq hd _ hsizeC
  obtain ⟨e, hshuf, hX⟩ := exists_blockShuffle_refinedJacquet_ne_zero hd hN d.shape
    d.cuspidalRefinement hCU τB hτB.1 P eP m ω' π hπq τ hτ f hf
  obtain ⟨α, hα⟩ : ∃ α : ∀ k : Fin (d.shape.flatten d.cuspidalRefinement).length,
      KPFamilyRep K H c ε D ((d.shape.flatten d.cuspidalRefinement).size k),
      HEq α (fun i : Fin (BlockShape.uniform N d₀ hd).length => π (e i)) := by
    rw [hCU]
    exact ⟨_, HEq.rfl⟩
  have hαk := heq_apply_of_shape_eq' hCU hα
  have hαirr : ∀ k, letI := (D ((d.shape.flatten d.cuspidalRefinement).size k)).topology
      (α k).obj.IsIrreducible := fun k =>
    kpFamilyRep_property_of_heq K H c ε D
      (fun s x => letI := (D s).topology; x.obj.IsIrreducible) (hsizeC k).symm (hαk k).symm
      (hπ _)
  have hCpos : 0 < (d.shape.flatten d.cuspidalRefinement).length := by
    rw [hCU]
    exact hN
  obtain ⟨X, hXmtp, φ, hφ⟩ := hX α hα (hmap _ hr _) hCpos
  have hcl := weakClass_eq_memberWeakClass_of_refinedJacquet_head hrev hfac hskew hrad hdiag hmap
    hcochain d hpos πs hπs mB ω τB hτB α hαirr (hmap _ hr _) hCpos ω' X hXmtp φ hφ
  let L : Fin d.length → ℕ := fun i => (d.segments i).val.length
  have hlen : (d.shape.flatten d.cuspidalRefinement).length = N := congrArg BlockShape.length hCU
  let φ' : (Σ i, Fin (L i)) ≃ Fin N :=
    (d.shape.flattenBlockEquiv d.cuspidalRefinement).trans (finCongr hlen)
  let letter : (Σ i, Fin (L i)) → KPWeakClass hn K H c D ε :=
    fun x => (d.segments x.1).memberWeakClass ((d.segments x.1).val.length - 1 - x.2)
  have hJ : kpRootShape (N * d₀) (BlockShape.leviRootSubsetEquiv (N * d₀) d.shape) = d.shape :=
    kpRootShape_leviRootSubsetEquiv _ _
  have hidx : ∀ q : Σ i, Fin (L i),
      blockIndex d.shape ((BlockShape.uniform N d₀ hd).index (φ' q) ⟨0, hd⟩) = q.1 := by
    intro q
    have h1 := index_zero_of_shape_eq' hCU (d.shape.flattenBlockEquiv d.cuspidalRefinement q)
    change blockIndex d.shape ((BlockShape.uniform N d₀ hd).index
      (Fin.cast hlen (d.shape.flattenBlockEquiv d.cuspidalRefinement q)) ⟨0, hd⟩) = q.1
    rw [h1, d.shape.flatten_index, Geometric.blockIndex_index]
    exact congrArg Sigma.fst
      ((d.shape.flattenBlockEquiv d.cuspidalRefinement).symm_apply_apply q)
  have hw : ∀ i, StrictMono fun j : Fin (L i) => e (φ' ⟨i, j⟩) := by
    intro i j j' hjj'
    apply hshuf
    · change Fin.cast hlen (d.shape.flattenBlockEquiv d.cuspidalRefinement ⟨i, j⟩) <
        Fin.cast hlen (d.shape.flattenBlockEquiv d.cuspidalRefinement ⟨i, j'⟩)
      rw [Fin.lt_def, Fin.val_cast, Fin.val_cast, ← Fin.lt_def]
      exact (d.shape.flattenBlockEquiv_lt_iff d.cuspidalRefinement _ _).mpr (Or.inr ⟨rfl, hjj'⟩)
    · rw [hJ, hidx, hidx]
  have h := IsWordInterleaving.of_shuffle (fun i => (d.segments i).val.length_pos) φ' e hw letter
  have hword : Langlands.Combinatorics.shuffleWord φ' e letter =
      List.ofFn fun p => kpWeakClassOf hn K H c D ε (π p) (hπ p) := by
    unfold Langlands.Combinatorics.shuffleWord
    congr 1
    funext p
    generalize hq : φ'.symm (e.symm p) = q
    have hφq : φ' q = e.symm p := by rw [← hq, Equiv.apply_symm_apply]
    have hep : e (Fin.cast (congrArg BlockShape.length hCU)
        (d.shape.flattenBlockEquiv d.cuspidalRefinement q)) = p := by
      change e (φ' q) = p
      rw [hφq, Equiv.apply_symm_apply]
    have hxy := (hαk (d.shape.flattenBlockEquiv d.cuspidalRefinement q)).trans
      (congr_arg_heq π hep)
    exact (hcl q.1 q.2).symm.trans (kpWeakClassOf_congr (hsizeC _) hxy _ _)
  rw [hword] at h
  exact h

/-- The members of the segments of an ordering on its cuspidal shape, each segment in decreasing
order: the entry at the `j`-th subblock of block `i` is the member of `Δᵢ` at the position
`ℓᵢ - 1 - j`, where `ℓᵢ` is the length of `Δᵢ`. -/
def cuspidalFactorsDown {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (j : Fin d.cuspidalShape.length) : KPFamilyRep K H c ε D (d.cuspidalShape.size j) :=
  (d.segments (d.cuspidalIndex j).1).val.member
    ((d.segments (d.cuspidalIndex j).1).val.length - 1 - (d.cuspidalIndex j).2)

/-- The entry of `d.cuspidalFactorsDown` at the `j`-th subblock of block `i` is the member of the
`i`-th segment at the position `ℓᵢ - 1 - j`. -/
theorem cuspidalFamilyDown_heq {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (i : Fin d.length) (j : Fin (d.segments i).val.length) :
    HEq (d.cuspidalFactorsDown (d.shape.flattenBlockEquiv d.cuspidalRefinement ⟨i, j⟩))
      ((d.segments i).val.member ((d.segments i).val.length - 1 - j)) := by
  have h := (d.shape.flattenBlockEquiv d.cuspidalRefinement).symm_apply_apply ⟨i, j⟩
  have h2 := congr_arg_heq (fun q : (Σ i, Fin (d.cuspidalRefinement i).length) =>
    (d.segments q.1).val.factorsDown q.2) h
  exact_conv h2

/-- The entries of `d.cuspidalFactorsDown` in the subblocks of block `i` are the members of the
`i`-th segment in decreasing order. -/
theorem nestedRankRep_cuspidalFamilyDown {r : ℕ}
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (i : Fin d.length) :
    nestedRankRep d.shape d.cuspidalRefinement K H c ε D d.cuspidalFactorsDown i =
      (d.segments i).val.factorsDown := by
  funext j
  exact eq_of_heq ((nestedRankRep_heq d.shape d.cuspidalRefinement K H c ε D _ i j).trans
    (d.cuspidalFamilyDown_heq i j))

/-- The entries of `d.cuspidalFactorsDown` are irreducible. -/
theorem cuspidalFamilyDown_isIrreducible {r : ℕ}
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (k : Fin d.cuspidalShape.length) :
    letI := (D (d.cuspidalShape.size k)).topology
    (d.cuspidalFactorsDown k).obj.IsIrreducible :=
  (d.segments (d.cuspidalIndex k).1).val.member_isIrreducible _
    (d.segments (d.cuspidalIndex k).1).property.1.1

/-- The entries of `d.cuspidalFactorsDown` are quasicuspidal. -/
theorem cuspidalFamilyDown_isKPQuasicuspidal {r : ℕ}
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (k : Fin d.cuspidalShape.length) :
    letI := (D (d.cuspidalShape.size k)).topology
    IsKPQuasicuspidal (𝒢 (d.cuspidalShape.size k)) (D (d.cuspidalShape.size k)) hn
      (d.cuspidalFactorsDown k).obj.representation :=
  (d.segments (d.cuspidalIndex k).1).member_isKPQuasicuspidal _

set_option maxHeartbeats 4000000 in
/-- **A product of segment heads embeds in a cuspidal induction.** Assume that every head of a
cuspidal segment is a socle of the reversed segment, the pairing and cocycle identities `hskew`,
`hrad`, `hdiag` and shape comparisons `hmap` with trivial cochains. Let `d` be an ordering of
positive rank `r` whose cuspidal shape has at least one block, let `P` be the product
`L(Δ₁) × ⋯ × L(Δₖ)` along `d` for the central character `ω`, and let `I` be a root subset,
contained in the root subset of `d.shape`, whose shape is the cuspidal shape of `d`. Then some
metaplectic tensor product `X` of the members of the segments of `d`, each segment in decreasing
order (`d.cuspidalFactorsDown`), on the cuspidal shape has the following property: `P`, read on
the whole covered group, embeds in the normalized induction from the standard covered Levi of `I`
of the reading of `X`. -/
theorem exists_injective_kpLeviInduction_of_isCosocleProduct
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {r : ℕ} (hr : 0 < r) (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (I : Finset (Fin (r - 1))) (hI : kpRootShape r I = d.shape.flatten d.cuspidalRefinement)
    (hIJ : I ⊆ BlockShape.leviRootSubsetEquiv r d.shape)
    (hC : 0 < (d.shape.flatten d.cuspidalRefinement).length)
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε) (hP : d.IsCosocleProduct ω P) :
    ∃ X : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε
        (d.shape.flatten d.cuspidalRefinement),
      IsGenuineMetaplecticTensorProduct (d.shape.flatten d.cuspidalRefinement) n (𝒢 r) hn (D r) ε
        (fun k => K ((d.shape.flatten d.cuspidalRefinement).size k)) H c
        (hmap r hr (d.shape.flatten d.cuspidalRefinement)) hA
        (fun k => D ((d.shape.flatten d.cuspidalRefinement).size k)) hC d.cuspidalFactorsDown ω
        X ∧
      (letI := (D r).topology
       ∃ g : SmoothRep.pullback (kpWholeLeviEquiv (𝒢 r) (D r)) P.obj ⟶
          (kpLeviInduction.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)).obj
            (SmoothRep.pullback (kpShapeLeviEquiv (𝒢 r) (D r) I hI) X.obj),
        Function.Injective (SmoothRep.hom g)) := by
  classical
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let _ : IsTopologicalGroup (𝒢 r).Extension := (D r).isTopologicalGroup
  obtain ⟨hpos, πs, hπs, mB, τB, hτB, ⟨eP⟩⟩ | ⟨h0, _⟩ := hP
  swap
  · exfalso
    have : IsEmpty (Fin d.shape.length) := by
      change IsEmpty (Fin d.length)
      rw [h0]
      infer_instance
    have h := d.shape.sum_eq
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact hr.ne' h.symm
  have hτB' := (isGenuineMetaplecticTensorProduct_iff_of_comparison (e := n) (he := hn)
    (hexp := hA) (hB := hpos) (m := mB) (m' := hmap r hr d.shape) (π := πs) (ω := ω)
    (τ := τB)).mp hτB
  have hS : ∀ i, 0 < (d.cuspidalRefinement i).length := fun i => (d.segments i).val.length_pos
  choose ωs hωs using hπs
  have hπirr : ∀ i, letI := (D (d.shape.size i)).topology; (πs i).obj.IsIrreducible := by
    intro i
    obtain ⟨_, _, _, hhead⟩ := hωs i
    exact hhead.1
  have hInner : ∀ i, IsGenuineMetaplecticTensorProduct (d.cuspidalRefinement i) n
      (𝒢 (d.shape.size i)) hn (D (d.shape.size i)) ε
      (fun j => K ((d.cuspidalRefinement i).size j)) H c
      (hmap _ (d.shape.positive i) (d.cuspidalRefinement i)) hA
      (fun j => D ((d.cuspidalRefinement i).size j)) (hS i)
      (nestedRankRep d.shape d.cuspidalRefinement K H c ε D d.cuspidalFactorsDown i) (ωs i)
      (letI := (D (d.shape.size i)).topology
       (kpNormalizedJacquet (𝒢 (d.shape.size i)) (D (d.shape.size i)) hn ε
        (d.cuspidalRefinement i)).obj (πs i)) := by
    intro i
    rw [d.nestedRankRep_cuspidalFamilyDown i]
    exact KPCuspidalSegment.isGenuineMetaplecticTensorProduct_headJacquet hrev hskew hrad hdiag
      hmap (d.segments i) (ωs i) (πs i) (hωs i)
      (hmap _ (d.shape.positive i) (d.cuspidalRefinement i))
  obtain ⟨X, f, hX, hf⟩ := exists_refinedCoveredInduction_tensor_embedding d.shape
    d.cuspidalRefinement K hn H c ε D (hmap r hr d.shape)
    (fun i => hmap _ (d.shape.positive i) (d.cuspidalRefinement i)) (hmap r hr _) hpos hS hC πs
    τB d.cuspidalFactorsDown (hcochain r hr d.shape)
    (fun i => hcochain _ (d.shape.positive i) (d.cuspidalRefinement i)) (hcochain r hr _) ω
    hπirr hτB' ωs hInner
  refine ⟨X, hX, ?_⟩
  let J := BlockShape.leviRootSubsetEquiv r d.shape
  have hJ : kpRootShape r J = d.shape := kpRootShape_leviRootSubsetEquiv _ _
  let k := kpWholeLeviEquiv (𝒢 r) (D r)
  let eP' : SmoothRep.pullback k P.obj ≅
      SmoothRep.pullback k ((kpNormalizedInduction (𝒢 r) (D r) hn ε d.shape).obj τB).obj :=
    (SmoothRep.pullbackFunctor k).mapIso ((ObjectProperty.ι _).mapIso eP)
  let iB := kpNormalizedInductionShapeIso (𝒢 r) (D r) hn ε J hJ τB
  let fJ := (SmoothRep.pullbackFunctor (kpShapeLeviEquiv (𝒢 r) (D r) J hJ)).map f
  let RI := refinedCoveredInductionKPLeviIso (𝒢 r) (D r) hn d.shape d.cuspidalRefinement hIJ hI hJ
    X.obj
  have hg1 : Function.Injective (SmoothRep.hom (fJ ≫ RI.hom)) :=
    (SmoothRep.hom_hom_injective RI).comp hf
  have hInd := kpLeviInduction_mapsShortExactIntertwiners (𝒢 r) (D r) hn (Finset.subset_univ J)
    ((kpLeviParabolicGeometry F r n (𝒢 r) (D r) hn).2.2.1 J Finset.univ (Finset.subset_univ J))
  obtain ⟨st⟩ := (kpLeviParabolicStages F r n (𝒢 r) (D r) hn).2 I J Finset.univ hIJ
    (Finset.subset_univ J)
  let X_I := SmoothRep.pullback (kpShapeLeviEquiv (𝒢 r) (D r) I hI) X.obj
  refine ⟨eP'.hom ≫ iB.hom ≫
    (kpLeviInduction.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ J)).map (fJ ≫ RI.hom) ≫
    (st.app X_I).hom, ?_⟩
  exact (SmoothRep.hom_hom_injective (st.app X_I)).comp
    ((ExactSmoothTransport.map_injective _ hInd _ hg1).comp
      ((SmoothRep.hom_hom_injective iB).comp (SmoothRep.hom_hom_injective eP')))

end KPMultisegmentOrdering

end Family

section Hilbert

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "Kₕ" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)

include hH hψ in
/-- For the Kazhdan–Patterson covers defined by the Hilbert pairing, every head `L(Δ)_ω` of a
cuspidal segment `Δ` is a socle `Z(Δ.reverse)_ω` of the reversed segment. -/
theorem kpHeadIsReversedSocle_hilbertFamily : KPHeadIsReversedSocle hn hA Kₕ H c D ε := by
  intro Δ ω L hL
  obtain ⟨Δ₀, ⟨hbase, hquasi⟩, hexpo⟩ := Δ
  exact Δ₀.reverse_isKPSegmentSocle_of_kpHead hζ hn hA H hH c hc ψ hψ D ε hbase hquasi hexpo ω L hL

end Hilbert

end Langlands.KazhdanPatterson
