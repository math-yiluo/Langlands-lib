import Langlands.Covering.KazhdanPatterson.KPAdjacentCoarseFamily
import Langlands.Covering.KazhdanPatterson.KPUniformRankOneSocle
import Langlands.Covering.KazhdanPatterson.RefinedCoverLeviFunctorIsos
import Langlands.Covering.KazhdanPatterson.RefinedCoveredInnerScalar
import Langlands.Representation.Derivative.LevelCalculus
import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons
import Langlands.Covering.KazhdanPatterson.KPTensorRealizations
import Langlands.Covering.KazhdanPatterson.KPLeviInductionDeterminantTwist

/-! # Reducibility of an adjacent two-block product inside the intermediate covered Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)
open Aubert.General (conjugationFunctor conjugationEquiv)

universe u

attribute [local instance] trivialCoefficientAction

section Embedding

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d) {p : ℕ} (hp : p + 1 < m)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

set_option quotPrecheck false

local notation "BI" => BlockShape.uniform m d hd
local notation "Bc" => BlockShape.adjacentMerge (BlockShape.uniform m d hd) p hp
local notation "Sc" => BlockShape.adjacentRefinement (BlockShape.uniform m d hd) p hp

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem adjacentMerge_length_pos : 0 < (Bc).length := by
  change 0 < m - 1
  omega

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem adjacent_flatten_length_pos : 0 < ((Bc).flatten (Sc)).length := by
  rw [adjacent_flatten_length hd hp]
  omega

theorem adjacentCoarseFamily_isIrreducible (lam : Fin m → KPFamilyRep K H c ε D d)
    (hlam : ∀ k, letI := (D d).topology; (lam k).obj.IsIrreducible)
    (δ : KPFamilyRep K H c ε D (2 * d)) (hδ : letI := (D (2 * d)).topology; δ.obj.IsIrreducible)
    (i : Fin (Bc).length) :
    letI := (D ((Bc).size i)).topology
    (adjacentCoarseFamily hd hp K H c ε D lam δ i).obj.IsIrreducible := by
  by_cases hi : i.val = p
  · have h : adjacentCoarseFamily hd hp K H c ε D lam δ i =
        rankCastRep K H c ε D (adjacentMerge_uniform_size_merged hd hp i hi).symm δ := by
      unfold adjacentCoarseFamily
      rw [dite_eq_left_of_eq_true (eq_true hi)]
    rw [h]
    exact rankCastRep_isIrreducible K H c ε D _ δ hδ
  · have h : adjacentCoarseFamily hd hp K H c ε D lam δ i =
        rankCastRep K H c ε D (adjacentMerge_uniform_size_single hd hp i hi).symm
          (lam (adjacentLabel hd hp i)) := by
      unfold adjacentCoarseFamily
      rw [dite_eq_right_of_eq_false (eq_false hi)]
    rw [h]
    exact rankCastRep_isIrreducible K H c ε D _ _ (hlam _)

include hA in
/-- **Embedding of the adjacent coarse tensor.** Let `δ` be irreducible and let the factors
`lam k` be irreducible, each with a central character. Suppose the normalized Jacquet module of
`δ` along the uniform two-block shape is a metaplectic tensor product of `lam p, lam (p+1)` for a
comparison `mB`, and that the coarse comparison `mc`, the inner comparisons `mᵢ` and the flattened
comparison `m₀` have cochain identically one. Then a coarse metaplectic tensor product of the
adjacent coarse family embeds in the refined relative induction of a fine metaplectic tensor
product of the original factors, for the same ambient central character. -/
theorem exists_adjacent_tensor_embedding (lam : Fin m → KPFamilyRep K H c ε D d)
    (hlam : ∀ k, letI := (D d).topology; (lam k).obj.IsIrreducible)
    (hlamω : ∀ k, ∃ ω : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ,
      letI := (D d).topology;
      ∀ (z : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension)
        (v : (lam k).obj),
        (lam k).obj.representation (z : ((K d).pointwiseMul (determinantTwist H c)).Extension) v =
          (ω z : ℂ) • v)
    (δ : KPFamilyRep K H c ε D (2 * d)) (hδirr : letI := (D (2 * d)).topology; δ.obj.IsIrreducible)
    (mB : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform 2 d hd)
        (fun i => K ((BlockShape.uniform 2 d hd).size i)) H c)
      ((K (2 * d)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
      ((BlockShape.uniform 2 d hd).leviEmbedding F))
    (ω₂ : Subgroup.center ((K (2 * d)).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (hδ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 d hd) n
      ((K (2 * d)).pointwiseMul (determinantTwist H c)) hn (D (2 * d)) ε
      (fun i => K ((BlockShape.uniform 2 d hd).size i)) H c mB hA
      (fun i => D ((BlockShape.uniform 2 d hd).size i)) Nat.zero_lt_two
      (fun j => lam ⟨p + j.val, by have := j.isLt; change j.val < 2 at this; omega⟩) ω₂
      ((kpNormalizedJacquet ((K (2 * d)).pointwiseMul (determinantTwist H c)) (D (2 * d)) hn ε
        (BlockShape.uniform 2 d hd)).obj δ))
    (mc : NormalizedTwoCocycle.MapData (blockLeviCocycle (Bc) (fun i => K ((Bc).size i)) H c)
      ((K (m * d)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((Bc).leviEmbedding F))
    (hmc : ∀ g, mc.cochain g = 1)
    (mᵢ : ∀ i, NormalizedTwoCocycle.MapData
      (blockLeviCocycle ((Sc) i) (fun j => K (((Sc) i).size j)) H c)
      ((K ((Bc).size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
      (((Sc) i).leviEmbedding F))
    (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
    (m₀ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle ((Bc).flatten (Sc)) (fun k => K (((Bc).flatten (Sc)).size k)) H c)
      ((K (m * d)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
      (((Bc).flatten (Sc)).leviEmbedding F))
    (hm₀ : ∀ g, m₀.cochain g = 1)
    (ωA : Subgroup.center ((K (m * d)).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (Aτ : letI := (D (m * d)).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion (Bc)
        ((K (m * d)).pointwiseMul (determinantTwist H c))) ε)
    (hAτ : IsGenuineMetaplecticTensorProduct (Bc) n ((K (m * d)).pointwiseMul (determinantTwist H c))
      hn (D (m * d)) ε (fun i => K ((Bc).size i)) H c mc hA (fun i => D ((Bc).size i))
      (adjacentMerge_length_pos hd hp) (adjacentCoarseFamily hd hp K H c ε D lam δ) ωA Aτ) :
    letI : TopologicalSpace ((K (m * d)).pointwiseMul (determinantTwist H c)).Extension :=
      (D (m * d)).topology
    ∃ (X : KPGenuineLeviSmoothRep.{u, u} ((K (m * d)).pointwiseMul (determinantTwist H c))
        (D (m * d)).topology ε ((Bc).flatten (Sc)))
      (f : Aτ.obj ⟶ (refinedCoveredInductionFunctor (Bc) (Sc)
        ((K (m * d)).pointwiseMul (determinantTwist H c)) (D (m * d)) hn).obj X.obj),
      IsGenuineMetaplecticTensorProduct ((Bc).flatten (Sc)) n
        ((K (m * d)).pointwiseMul (determinantTwist H c)) hn (D (m * d)) ε
        (fun k => K (((Bc).flatten (Sc)).size k)) H c m₀ hA
        (fun k => D (((Bc).flatten (Sc)).size k)) (adjacent_flatten_length_pos hd hp)
        (adjacentFineFamily hd hp K H c ε D lam) ωA X ∧
      Function.Injective (SmoothRep.hom f) := by
  choose ωᵢ hInner using exists_adjacent_inner_tensor hd hp K hn H c ε D hA lam hlam hlamω δ mB ω₂
    hδ mᵢ hmᵢ
  exact exists_refinedCoveredInduction_tensor_embedding (Bc) (Sc) K hn H c ε D mc mᵢ m₀
    (adjacentMerge_length_pos hd hp) (adjacentRefinement_length_pos hd hp)
    (adjacent_flatten_length_pos hd hp) (adjacentCoarseFamily hd hp K H c ε D lam δ) Aτ
    (adjacentFineFamily hd hp K H c ε D lam) hmc hmᵢ hm₀ ωA
    (adjacentCoarseFamily_isIrreducible hd hp K H c ε D lam hlam δ hδirr) hAτ ωᵢ hInner

end Embedding

section Transport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

include hA in
/-- A metaplectic tensor product on a shape matching a root subset transfers to any other shape
matching the same root subset, for any comparison, with a heterogeneously equal family; the two
representations agree on the standard covered Levi. -/
theorem exists_tensor_of_rootShape_eq {r : ℕ} (I : Finset (Fin (r - 1))) (C B' : BlockShape r)
    (hC : kpRootShape r I = C) (hB : kpRootShape r I = B') (hCpos : 0 < C.length)
    (hBpos : 0 < B'.length)
    (α : ∀ k : Fin C.length, KPFamilyRep K H c ε D (C.size k))
    (β : ∀ k : Fin B'.length, KPFamilyRep K H c ε D (B'.size k)) (hαβ : HEq α β)
    (m₀ : NormalizedTwoCocycle.MapData (blockLeviCocycle C (fun k => K (C.size k)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (C.leviEmbedding F))
    (m₁ : NormalizedTwoCocycle.MapData (blockLeviCocycle B' (fun k => K (B'.size k)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B'.leviEmbedding F))
    (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (X : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε C)
    (hX : IsGenuineMetaplecticTensorProduct C n ((K r).pointwiseMul (determinantTwist H c)) hn
      (D r) ε (fun k => K (C.size k)) H c m₀ hA (fun k => D (C.size k)) hCpos α ω X) :
    ∃ X' : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
        (D r).topology ε B',
      IsGenuineMetaplecticTensorProduct B' n ((K r).pointwiseMul (determinantTwist H c)) hn
        (D r) ε (fun k => K (B'.size k)) H c m₁ hA (fun k => D (B'.size k)) hBpos β ω X' ∧
      (letI := (D r).topology;
        Nonempty (SmoothRep.pullback (kpShapeLeviEquiv _ (D r) I hC) X.obj ≅
          SmoothRep.pullback (kpShapeLeviEquiv _ (D r) I hB) X'.obj)) := by
  subst hC
  subst hB
  obtain rfl := eq_of_heq hαβ
  exact ⟨X, (isGenuineMetaplecticTensorProduct_iff_of_comparison (kpRootShape r I) n
    ((K r).pointwiseMul (determinantTwist H c)) hn (D r) ε (fun k => K ((kpRootShape r I).size k))
    H c m₁ m₀ hA (fun k => D ((kpRootShape r I).size k)) hBpos α ω X).mpr hX, ⟨Iso.refl _⟩⟩

end Transport

section FineFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d) {p : ℕ} (hp : p + 1 < m)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))

/-- The fine family on the flattened adjacent refinement is the original family. -/
theorem heq_adjacentFineFamily (lam : Fin m → KPFamilyRep K H c ε D d) :
    HEq (adjacentFineFamily hd hp K H c ε D lam) lam := by
  apply Function.hfunext (congrArg Fin (adjacent_flatten_length hd hp))
  intro k k' hkk
  have hv : k.val = k'.val := (Fin.heq_ext_iff (adjacent_flatten_length hd hp)).mp hkk
  apply heq_of_eq
  exact congrArg lam (Fin.ext hv)

end FineFamily


section Contradiction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d) {p : ℕ} (hp : p + 1 < m)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

set_option quotPrecheck false

local notation "BI" => BlockShape.uniform m d hd
local notation "Bc" => BlockShape.adjacentMerge (BlockShape.uniform m d hd) p hp
local notation "Sc" => BlockShape.adjacentRefinement (BlockShape.uniform m d hd) p hp
local notation "pc" => BlockShape.adjacentMergeIndex (BlockShape.uniform m d hd) p hp

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem adjacentRefinement_merged_length : ((Sc) pc).length = 2 := by
  change (BI).adjacentInnerLength p pc = 2
  unfold BlockShape.adjacentInnerLength
  split_ifs with h
  · rfl
  · exact absurd rfl h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem adjacent_flatIndex_val (k : ℕ) (hk : k < 2) :
    ((Bc).flattenBlockEquiv (Sc) ⟨pc, ⟨k, (adjacentRefinement_merged_length hd hp).symm ▸ hk⟩⟩).val =
      p + k := by
  have h := cast_flattenBlockEquiv_adjacent hd hp
    ⟨pc, ⟨k, (adjacentRefinement_merged_length hd hp).symm ▸ hk⟩⟩
  have hv := congrArg Fin.val h
  rw [Fin.val_cast] at hv
  have h2 := BlockShape.adjacentBlockEquiv_val (BI) p hp
    ⟨pc, ⟨k, (adjacentRefinement_merged_length hd hp).symm ▸ hk⟩⟩
  have hg : ((BI).adjacentMergeIndex p hp).val = p := rfl
  have hi : (if p < ((BI).adjacentMergeIndex p hp).val then 1 else 0) = 0 := by
    rw [hg]
    simp
  dsimp only at h2
  omega

local notation "σM" => (K (m * d)).pointwiseMul (determinantTwist H c)
local notation "IU" => BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd)
local notation "JM" => BlockShape.leviRootSubsetEquiv (m * d)
  (BlockShape.adjacentMerge (BlockShape.uniform m d hd) p hp)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpRootShape_uniform_eq_adjacent_flatten :
    kpRootShape (m * d) (IU) = (Bc).flatten (Sc) :=
  (kpRootShape_leviRootSubsetEquiv (m * d) (BI)).trans (adjacent_flatten_eq_uniform hd hp).symm

/-- Cuspidality of a metaplectic tensor product of quasicuspidal factors, read on the standard
covered Levi of a matching root subset. -/
theorem isKPStandardCuspidal_pullback_of_tensor' {r : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (Dσ : LocalSplitData (projection σ)) (I : Finset (Fin (r - 1))) (B' : BlockShape r)
    (hB' : kpRootShape r I = B') (hB : 0 < B'.length)
    (κ : ∀ i : Fin B'.length, CentralTwoCocycle (GeneralLinear (B'.size i) F) (rootsOfUnity n F))
    (mB : NormalizedTwoCocycle.MapData (blockLeviCocycle B' κ H c) σ
      (MonoidHom.id (rootsOfUnity n F)) (B'.leviEmbedding F))
    (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B' κ H c i)))
    (π : ∀ i : Fin B'.length, letI := (Dᵢ i).topology;
      GenuineSmoothRep.{u, u, u} (inl (twistedBlockCocycle B' κ H c i)) ε)
    (hπ : ∀ i, letI := (Dᵢ i).topology;
      IsKPQuasicuspidal (twistedBlockCocycle B' κ H c i) (Dᵢ i) hn (π i).obj.representation)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ Dσ.topology ε B')
    (hτ : IsGenuineMetaplecticTensorProduct B' n σ hn Dσ ε κ H c mB hA Dᵢ hB π ω τ) :
    IsKPStandardCuspidal σ Dσ hn I (letI := Dσ.topology;
      SmoothRep.pullback (kpShapeLeviEquiv σ Dσ I hB') τ.obj) := by
  subst hB'
  exact isKPStandardCuspidal_of_isGenuineMetaplecticTensorProduct σ Dσ hn ε I hB κ H c mB hA Dᵢ π
    hπ ω τ hτ

set_option maxHeartbeats 8000000 in
include hA in
/-- **Reducibility inside the adjacent merge.** Let `lam` be irreducible quasicuspidal genuine
representations with central characters, and let `X` be a fine metaplectic tensor product of the
family `lam` on the flattened adjacent refinement. Let `Aτ` be a coarse metaplectic tensor product
of the adjacent coarse family, with `δ` in the merged block, whose Jacquet module along the
uniform two-block shape is a tensor product of `lam p, lam (p+1)` for the supplied comparison
`mB`. Let the inner comparisons `mᵢ` have cochain identically one, and let `f` be a supplied
injective morphism from `Aτ` to the refined relative induction of `X`. If the `n`-th power of a
lifted scalar separates `lam p` and `lam (p+1)`, that induction is reducible. -/
theorem not_isIrreducible_refinedCoveredInduction_adjacent
    (lam : Fin m → KPFamilyRep K H c ε D d)
    (hlam : ∀ k, letI := (D d).topology; (lam k).obj.IsIrreducible)
    (hlamω : ∀ k, ∃ ω : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ,
      letI := (D d).topology;
      ∀ (z : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension)
        (v : (lam k).obj),
        (lam k).obj.representation (z : ((K d).pointwiseMul (determinantTwist H c)).Extension) v =
          (ω z : ℂ) • v)
    (hlamq : ∀ k, letI := (D d).topology;
      IsKPQuasicuspidal ((K d).pointwiseMul (determinantTwist H c)) (D d) hn
        (lam k).obj.representation)
    (a : Fˣ) (zf : Fin m → ℂ)
    (hzf : ∀ k, letI := (D d).topology; ∀ v : (lam k).obj,
      (lam k).obj.representation (coverScalarPower ((K d).pointwiseMul (determinantTwist H c)) n a)
        v = zf k • v)
    (hz : zf ⟨p, by omega⟩ ≠ zf ⟨p + 1, hp⟩)
    (δ : KPFamilyRep K H c ε D (2 * d))
    (mB : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform 2 d hd)
        (fun i => K ((BlockShape.uniform 2 d hd).size i)) H c)
      ((K (2 * d)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
      ((BlockShape.uniform 2 d hd).leviEmbedding F))
    (ω₂ : Subgroup.center ((K (2 * d)).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (hδ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 d hd) n
      ((K (2 * d)).pointwiseMul (determinantTwist H c)) hn (D (2 * d)) ε
      (fun i => K ((BlockShape.uniform 2 d hd).size i)) H c mB hA
      (fun i => D ((BlockShape.uniform 2 d hd).size i)) Nat.zero_lt_two
      (fun j => lam ⟨p + j.val, by have := j.isLt; change j.val < 2 at this; omega⟩) ω₂
      ((kpNormalizedJacquet ((K (2 * d)).pointwiseMul (determinantTwist H c)) (D (2 * d)) hn ε
        (BlockShape.uniform 2 d hd)).obj δ))
    (mc : NormalizedTwoCocycle.MapData (blockLeviCocycle (Bc) (fun i => K ((Bc).size i)) H c)
      (σM) (MonoidHom.id _) ((Bc).leviEmbedding F))
    (mᵢ : ∀ i, NormalizedTwoCocycle.MapData
      (blockLeviCocycle ((Sc) i) (fun j => K (((Sc) i).size j)) H c)
      ((K ((Bc).size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
      (((Sc) i).leviEmbedding F))
    (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
    (m₀ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle ((Bc).flatten (Sc)) (fun k => K (((Bc).flatten (Sc)).size k)) H c)
      (σM) (MonoidHom.id _) (((Bc).flatten (Sc)).leviEmbedding F))
    (mI : NormalizedTwoCocycle.MapData (blockLeviCocycle (BI) (fun k => K ((BI).size k)) H c)
      (σM) (MonoidHom.id _) ((BI).leviEmbedding F))
    (ωA : Subgroup.center (σM).Extension →* ℂˣ)
    (Aτ : letI := (D (m * d)).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion (Bc) (σM)) ε)
    (hAτ : IsGenuineMetaplecticTensorProduct (Bc) n (σM) hn (D (m * d)) ε
      (fun i => K ((Bc).size i)) H c mc hA (fun i => D ((Bc).size i))
      (adjacentMerge_length_pos hd hp) (adjacentCoarseFamily hd hp K H c ε D lam δ) ωA Aτ)
    (X : KPGenuineLeviSmoothRep.{u, u} (σM) (D (m * d)).topology ε ((Bc).flatten (Sc)))
    (hX : IsGenuineMetaplecticTensorProduct ((Bc).flatten (Sc)) n (σM) hn (D (m * d)) ε
      (fun k => K (((Bc).flatten (Sc)).size k)) H c m₀ hA
      (fun k => D (((Bc).flatten (Sc)).size k)) (adjacent_flatten_length_pos hd hp)
      (adjacentFineFamily hd hp K H c ε D lam) ωA X)
    (f : letI : TopologicalSpace (σM).Extension := (D (m * d)).topology
      Aτ.obj ⟶ (refinedCoveredInductionFunctor (Bc) (Sc) (σM) (D (m * d)) hn).obj X.obj)
    (hf : letI : TopologicalSpace (σM).Extension := (D (m * d)).topology
      Function.Injective (SmoothRep.hom f)) :
    ¬ (letI : TopologicalSpace (σM).Extension := (D (m * d)).topology
      ((refinedCoveredInductionFunctor (Bc) (Sc) (σM) (D (m * d)) hn).obj X.obj).IsIrreducible) := by
  intro hirr
  let : TopologicalSpace (σM).Extension := (D (m * d)).topology
  let : IsTopologicalGroup (σM).Extension := (D (m * d)).isTopologicalGroup
  obtain ⟨ω₀, hInner⟩ := exists_adjacent_inner_tensor hd hp K hn H c ε D hA lam hlam hlamω δ mB ω₂
    hδ mᵢ hmᵢ (pc)
  have hpos : 0 < ((Sc) (pc)).length := adjacentRefinement_length_pos hd hp (pc)
  have hαeq : nestedRankRep (Bc) (Sc) K H c ε D (adjacentFineFamily hd hp K H c ε D lam) (pc)
      ⟨0, hpos⟩ = lam ⟨p, by omega⟩ := by
    refine eq_of_heq ((heq_nestedRankRep K H c ε D (Bc) (Sc) _ (pc) ⟨0, hpos⟩).trans
      (heq_of_eq (congrArg lam (Fin.ext ?_))))
    rw [Fin.val_cast]
    exact adjacent_flatIndex_val hd hp 0 (by norm_num)
  have ha₀ : letI := (D (((Sc) (pc)).size ⟨0, hpos⟩)).topology;
      ∀ v : (nestedRankRep (Bc) (Sc) K H c ε D
        (adjacentFineFamily hd hp K H c ε D lam) (pc) ⟨0, hpos⟩).obj,
      (nestedRankRep (Bc) (Sc) K H c ε D (adjacentFineFamily hd hp K H c ε D lam) (pc)
        ⟨0, hpos⟩).obj.representation
        (coverScalarPower ((K (((Sc) (pc)).size ⟨0, hpos⟩)).pointwiseMul (determinantTwist H c))
          n a) v = zf ⟨p, by omega⟩ • v := by
    rw [hαeq]
    exact hzf _
  have hscal := refinedCoveredFineJacquet_innerScalar_apply (Bc) (Sc) K hn H c ε D hA mc mᵢ m₀
    (adjacentMerge_length_pos hd hp) (adjacentRefinement_length_pos hd hp)
    (adjacentCoarseFamily hd hp K H c ε D lam δ) Aτ (adjacentFineFamily hd hp K H c ε D lam) ωA
    hAτ (pc) ω₀ hInner ⟨0, hpos⟩ a (zf ⟨p, by omega⟩) ha₀
  -- the embedding is an isomorphism
  have hsurj : Function.Surjective (SmoothRep.hom f) := by
    let : ((refinedCoveredInductionFunctor (Bc) (Sc) (σM) (D (m * d)) hn).obj
      X.obj).representation.IsIrreducible := hirr
    refine (Representation.IsIrreducible.surjective_or_eq_zero (SmoothRep.hom f)).resolve_right ?_
    intro h0
    let : Aτ.obj.representation.IsIrreducible := hAτ.1
    have : Nontrivial Aτ.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (leviPreimage (Bc) (σM)))
      (Aτ.obj.representation.asModule)
    obtain ⟨v, hv⟩ := exists_ne (0 : Aτ.obj)
    apply hv
    apply hf
    rw [map_zero]
    exact LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap h0) v
  have : IsIso f := Derivative.LevelCalculus.isIso_of_bijective f hf hsurj
  let rIso := (refinedCoveredFineJacquetFunctor (Bc) (Sc) (σM) (D (m * d)) hn).mapIso (asIso f)
  let zC := coveredLeviBlockScalarPower ((Bc).flatten (Sc)) (σM)
    (fun k => K (((Bc).flatten (Sc)).size k)) H c m₀ n ((Bc).flattenBlockEquiv (Sc) ⟨pc, ⟨0, hpos⟩⟩) a
  have hscal2 : ∀ w : (refinedCoveredFineJacquetFunctor (Bc) (Sc) (σM) (D (m * d)) hn).obj
      ((refinedCoveredInductionFunctor (Bc) (Sc) (σM) (D (m * d)) hn).obj X.obj),
      ((refinedCoveredFineJacquetFunctor (Bc) (Sc) (σM) (D (m * d)) hn).obj
        ((refinedCoveredInductionFunctor (Bc) (Sc) (σM) (D (m * d)) hn).obj X.obj)).representation
        zC w = zf ⟨p, by omega⟩ • w := by
    intro w
    have hw : SmoothRep.hom rIso.hom (SmoothRep.hom rIso.inv w) = w := by
      change SmoothRep.hom (rIso.inv ≫ rIso.hom) w = w
      rw [rIso.inv_hom_id]
      rfl
    rw [← hw]
    have h1 := Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom rIso.hom) zC
      (SmoothRep.hom rIso.inv w)
    refine h1.symm.trans ?_
    rw [hscal, map_smul]
  -- transport to the standard Levi family
  have hIJ : IU ⊆ JM := kpUniform_roots_subset_adjacentMerge hd hp
  have hC₀ : kpRootShape (m * d) (IU) = (Bc).flatten (Sc) :=
    kpRootShape_uniform_eq_adjacent_flatten hd hp
  have hB₀ : kpRootShape (m * d) (JM) = Bc := kpRootShape_leviRootSubsetEquiv (m * d) (Bc)
  let eI := kpShapeLeviEquiv (σM) (D (m * d)) (IU) hC₀
  let X'' := SmoothRep.pullback eI X.obj
  let iso1 := refinedCoveredInductionKPLeviIso (σM) (D (m * d)) hn (Bc) (Sc) hIJ hC₀ hB₀ X.obj
  let iso2 := refinedCoveredFineJacquetKPLeviIso (σM) (D (m * d)) hn (Bc) (Sc) hIJ hC₀ hB₀
    ((refinedCoveredInductionFunctor (Bc) (Sc) (σM) (D (m * d)) hn).obj X.obj)
  let Ψ := iso2 ≪≫ (kpLeviJacquet.{u, u} (σM) (D (m * d)) hn hIJ).mapIso iso1
  let zI := eI.symm zC
  have hR : ∀ u : (kpLeviJacquet.{u, u} (σM) (D (m * d)) hn hIJ).obj
      ((kpLeviInduction.{u, u} (σM) (D (m * d)) hn hIJ).obj X''),
      ((kpLeviJacquet.{u, u} (σM) (D (m * d)) hn hIJ).obj
        ((kpLeviInduction.{u, u} (σM) (D (m * d)) hn hIJ).obj X'')).representation zI u =
        zf ⟨p, by omega⟩ • u := by
    intro u
    have hu : SmoothRep.hom Ψ.hom (SmoothRep.hom Ψ.inv u) = u := by
      change SmoothRep.hom (Ψ.inv ≫ Ψ.hom) u = u
      rw [Ψ.inv_hom_id]
      rfl
    rw [← hu]
    have h1 := Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom Ψ.hom) zI
      (SmoothRep.hom Ψ.inv u)
    refine h1.symm.trans ?_
    have h2 : ((refinedCoveredFineJacquetFunctor (Bc) (Sc) (σM) (D (m * d)) hn).obj
        ((refinedCoveredInductionFunctor (Bc) (Sc) (σM) (D (m * d)) hn).obj X.obj)).representation
          (eI zI) (SmoothRep.hom Ψ.inv u) = zf ⟨p, by omega⟩ • SmoothRep.hom Ψ.inv u := by
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact hscal2 _
    exact (congrArg (SmoothRep.hom Ψ.hom) h2).trans (map_smul _ _ _)
  -- the swap and the two-step filtration
  let sw := BlockShape.adjacentSwap (BI) p hp
  have hpm : p < m := by omega
  have hswp : sw ⟨p, hpm⟩ = ⟨p + 1, hp⟩ := by
    change Equiv.swap (⟨p, hpm⟩ : Fin m) ⟨p + 1, hp⟩ ⟨p, hpm⟩ = ⟨p + 1, hp⟩
    rw [Equiv.swap_apply_left]
  have hsw : sw ≠ 1 := by
    intro h
    have h1 := hswp
    rw [h] at h1
    have h2 := congrArg Fin.val h1
    change p = p + 1 at h2
    omega
  let w := kpUniformPermutationLift hd (σM) sw
  let hconj := kpUniformPermutationLift_normalizes_standard hd (σM) sw
  have hwJ : w ∈ kpStandardLevi (σM) (JM) :=
    (kpUniformPermutationLift_mem_adjacentMerge_iff hd (σM) hp sw).mpr (Or.inr rfl)
  have hwI : w ∉ kpStandardLevi (σM) (IU) := by
    rw [kpStandardLevi, kpRootShape_leviRootSubsetEquiv]
    exact fun h => hsw ((kpUniformPermutationLift_mem_iff hd (σM) sw).mp h)
  have hwW : KPWeylAssociate (σM) (IU) (IU) w :=
    ⟨_, projection_kpUniformPermutationLift hd (σM) sw⟩
  have hX''c : IsKPStandardCuspidal (σM) (D (m * d)) hn (IU) X'' :=
    isKPStandardCuspidal_pullback_of_tensor' (hn := hn) (H := H) (c := c) (ε := ε) (hA := hA)
      (σM) (D (m * d)) (IU) ((Bc).flatten (Sc)) hC₀ (adjacent_flatten_length_pos hd hp)
      (fun k => K (((Bc).flatten (Sc)).size k)) m₀ (fun k => D (((Bc).flatten (Sc)).size k))
      (adjacentFineFamily hd hp K H c ε D lam) (fun k => hlamq _) ωA X hX
  obtain ⟨s, e, -, he1⟩ := kpLeviSelfJacquet_two_factor_filtration (σM) (D (m * d)) hn
    kpLeviCuspidalGeometricLemma (IU) (JM) hIJ X'' hX''c w hwJ hwI hwW hconj
    (fun g hgJ hgW hg => kpUniform_adjacentMerge_two_cosets hd (σM) hp g hgJ hgW hg)
  obtain ⟨φ⟩ := he1
  let : X.obj.representation.IsIrreducible := hX.1
  have : Nontrivial X.obj := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (leviPreimage ((Bc).flatten (Sc)) (σM))) (X.obj.representation.asModule)
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : X.obj)
  have hgr := gradedRepresentation_apply_of_smul s (e 1) zI (zf ⟨p, by omega⟩) hR
    (φ.toLinearEquiv.symm u₀)
  have h3 : φ.toLinearEquiv (φ.toLinearEquiv.symm u₀) = u₀ := LinearEquiv.apply_symm_apply _ _
  have hφ := Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap zI
    (φ.toLinearEquiv.symm u₀)
  have hconjact : ((conjugationFunctor w hconj).obj X'').representation zI u₀ =
      zf ⟨p, by omega⟩ • u₀ := by
    have h4 : φ.toLinearEquiv ((s.gradedRepresentation (e 1)).ρ zI (φ.toLinearEquiv.symm u₀)) =
        ((conjugationFunctor w hconj).obj X'').representation zI
          (φ.toLinearEquiv (φ.toLinearEquiv.symm u₀)) := hφ
    rw [hgr, map_smul, h3] at h4
    exact h4.symm
  -- the conjugated element is the next block scalar
  have hpos1 : 1 < ((Sc) (pc)).length := by
    rw [adjacentRefinement_merged_length hd hp]
    norm_num
  let q' := (Bc).flattenBlockEquiv (Sc) ⟨pc, ⟨1, hpos1⟩⟩
  let zC' := coveredLeviBlockScalarPower ((Bc).flatten (Sc)) (σM)
    (fun k => K (((Bc).flatten (Sc)).size k)) H c m₀ n q' a
  have hq' : q'.val = p + 1 := adjacent_flatIndex_val hd hp 1 (by norm_num)
  have hval : eI (conjugationEquiv w hconj zI) = zC' := by
    apply Subtype.ext
    rw [kpShapeLeviEquiv_val]
    change w⁻¹ * ((eI.symm zC : kpStandardLevi _ (IU)) : (σM).Extension) * w = zC'.val
    rw [kpShapeLeviEquiv_symm_val,
      coveredLeviBlockScalarPower_val_eq_of_eq K H c hA ((Bc).flatten (Sc)) (BI)
        (adjacent_flatten_eq_uniform hd hp) m₀ mI _ ⟨p, hpm⟩
        (adjacent_flatIndex_val hd hp 0 (by norm_num)) a]
    refine Eq.trans (kpUniformPermutationLift_inv_conj_blockScalarPower hd (σM)
      (fun k => K ((BI).size k)) H c mI hA sw ⟨p, hpm⟩ a) ?_
    refine Eq.trans (congrArg (fun j => (coveredLeviBlockScalarPower (BI) (σM)
      (fun k => K ((BI).size k)) H c mI n j a).val) hswp) ?_
    exact (coveredLeviBlockScalarPower_val_eq_of_eq K H c hA ((Bc).flatten (Sc)) (BI)
      (adjacent_flatten_eq_uniform hd hp) m₀ mI q' ⟨p + 1, hp⟩ hq' a).symm
  have hconjX : ((conjugationFunctor w hconj).obj X'').representation zI u₀ =
      X.obj.representation zC' u₀ := by
    change X.obj.representation (eI (conjugationEquiv w hconj zI)) u₀ = _
    rw [hval]
  have hq'cast : Fin.cast (adjacent_flatten_length hd hp) q' = ⟨p + 1, hp⟩ :=
    Fin.ext (by rw [Fin.val_cast]; exact hq')
  have hXact := hX.blockScalarPower_action ((Bc).flatten (Sc)) n (σM) hn (D (m * d)) ε
    (fun k => K (((Bc).flatten (Sc)).size k)) H c m₀ hA (fun k => D (((Bc).flatten (Sc)).size k))
    (adjacent_flatten_length_pos hd hp) q' a (zf (Fin.cast (adjacent_flatten_length hd hp) q'))
    (hzf _) u₀
  rw [hq'cast] at hXact
  have heq : zf ⟨p, by omega⟩ • u₀ = zf ⟨p + 1, hp⟩ • u₀ :=
    hconjact.symm.trans (hconjX.trans hXact)
  exact hz (smul_left_injective ℂ hu₀ heq)

end Contradiction

section KPFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  {m d : ℕ} (hd : 0 < d) {p : ℕ} (hp : p + 1 < m)

set_option quotPrecheck false

local notation "KK" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "GG" => fun s =>
  (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)

/-- The root subset of the covered Levi in which the blocks `p` and `p + 1` of the uniform shape
are merged. -/
def kpAdjacentMergeRoots : Finset (Fin (m * d - 1)) :=
  BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.adjacentMerge (BlockShape.uniform m d hd) p hp)

set_option maxHeartbeats 8000000 in
include hH hψ in
/-- **Reducibility of an adjacent pair inside the intermediate covered Levi.** Let `τ` be a
metaplectic tensor product of genuine representations `lam 0, …, lam (m-1)` of the Kazhdan–Patterson
cover of rank `d` on the uniform covered Levi, the `lam k` irreducible, quasicuspidal and with a
central character. Suppose the `n`-th power `coverScalarPower _ n a` of a lifted scalar acts on
each `lam k` by a scalar `zf k`, with `zf p ≠ zf (p+1)`, and a metaplectic tensor product of `(lam p, lam (p+1))` on the uniform two-block Levi of
rank `2 d` has reducible normalized induction. Then the normalized induction of `τ` from the
uniform covered Levi to the covered Levi merging the blocks `p` and `p+1` is reducible. -/
theorem not_isIrreducible_kpLeviInduction_adjacentMerge
    (lam : Fin m → KPFamilyRep (KK) H c ε D d)
    (hlam : ∀ k, letI := (D d).topology; (lam k).obj.IsIrreducible)
    (hlamω : ∀ k, ∃ ω : Subgroup.center ((GG) d).Extension →* ℂˣ,
      letI := (D d).topology;
      ∀ (z : Subgroup.center ((GG) d).Extension) (v : (lam k).obj),
        (lam k).obj.representation (z : ((GG) d).Extension) v = (ω z : ℂ) • v)
    (hlamq : ∀ k, letI := (D d).topology;
      IsKPQuasicuspidal ((GG) d) (D d) hn (lam k).obj.representation)
    (a : Fˣ) (zf : Fin m → ℂ)
    (hzf : ∀ k, letI := (D d).topology; ∀ v : (lam k).obj,
      (lam k).obj.representation (coverScalarPower ((GG) d) n a) v = zf k • v)
    (hz : zf ⟨p, by omega⟩ ≠ zf ⟨p + 1, hp⟩)
    (mB : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform 2 d hd)
        (fun i => (KK) ((BlockShape.uniform 2 d hd).size i)) H c)
      ((GG) (2 * d)) (MonoidHom.id _) ((BlockShape.uniform 2 d hd).leviEmbedding F))
    (ω₂ : Subgroup.center ((GG) (2 * d)).Extension →* ℂˣ)
    (τ₂ : letI := (D (2 * d)).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion (BlockShape.uniform 2 d hd)
        ((GG) (2 * d))) ε)
    (hτ₂ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 d hd) n ((GG) (2 * d)) hn
      (D (2 * d)) ε (fun i => (KK) ((BlockShape.uniform 2 d hd).size i)) H c mB hA
      (fun i => D ((BlockShape.uniform 2 d hd).size i)) Nat.zero_lt_two
      (fun j => lam ⟨p + j.val, by have := j.isLt; change j.val < 2 at this; omega⟩) ω₂ τ₂)
    (hred : ¬ (letI := (D (2 * d)).topology;
      ((kpNormalizedInduction ((GG) (2 * d)) (D (2 * d)) hn ε
        (BlockShape.uniform 2 d hd)).obj τ₂).obj.IsIrreducible))
    (mτ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform m d hd)
        (fun i => (KK) ((BlockShape.uniform m d hd).size i)) H c)
      ((GG) (m * d)) (MonoidHom.id _) ((BlockShape.uniform m d hd).leviEmbedding F))
    (ωτ : Subgroup.center ((GG) (m * d)).Extension →* ℂˣ)
    (τ : letI := (D (m * d)).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion (BlockShape.uniform m d hd)
        ((GG) (m * d))) ε)
    (hτ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform m d hd) n ((GG) (m * d)) hn
      (D (m * d)) ε (fun i => (KK) ((BlockShape.uniform m d hd).size i)) H c mτ hA
      (fun i => D ((BlockShape.uniform m d hd).size i)) (by change 0 < m; omega) lam ωτ τ) :
    letI : TopologicalSpace ((GG) (m * d)).Extension := (D (m * d)).topology
    ¬ ((kpLeviInduction.{u, u} ((GG) (m * d)) (D (m * d)) hn
        (kpUniform_roots_subset_adjacentMerge hd hp :
          BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd) ⊆
            kpAdjacentMergeRoots hd hp)).obj
      (SmoothRep.pullback (kpShapeLeviEquiv ((GG) (m * d)) (D (m * d))
        (BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd))
        (kpRootShape_leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd))) τ.obj)).IsIrreducible := by
  intro hirrτ
  let : TopologicalSpace ((GG) (m * d)).Extension := (D (m * d)).topology
  have hpm : p < m := by omega
  have hmd : 0 < m * d := Nat.mul_pos (by omega) hd
  have hBI : 0 < (BlockShape.uniform m d hd).length := by change 0 < m; omega
  have hzinj : Function.Injective (fun j : Fin 2 => zf ⟨p + j.val, by
      have := j.isLt; omega⟩) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hz
    · exact absurd hij.symm hz
    · rfl
  obtain ⟨δ, hδirr, hδ, -⟩ := exists_irreducible_jacquet_tensor_of_not_irreducible hd (KK) hn H c ε
    D hA mB (fun j => lam ⟨p + j.val, by have := j.isLt; change j.val < 2 at this; omega⟩)
    (fun i => hlamq _) a (fun j => zf ⟨p + j.val, by have := j.isLt; omega⟩) hzinj
    (fun i => hzf _) ω₂ τ₂ hτ₂ hred
  let mc := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hmd
    (BlockShape.adjacentMerge (BlockShape.uniform m d hd) p hp)
  let mᵢ := fun i => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ
    ((BlockShape.adjacentMerge (BlockShape.uniform m d hd) p hp).positive i)
    (BlockShape.adjacentRefinement (BlockShape.uniform m d hd) p hp i)
  let m₀ := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hmd
    ((BlockShape.adjacentMerge (BlockShape.uniform m d hd) p hp).flatten
      (BlockShape.adjacentRefinement (BlockShape.uniform m d hd) p hp))
  let mI := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hmd (BlockShape.uniform m d hd)
  obtain ⟨ωA, Aτ, hAτ⟩ := exists_isGenuineMetaplecticTensorProduct_some_centralCharacter
    (BlockShape.adjacentMerge (BlockShape.uniform m d hd) p hp) n ((GG) (m * d)) hn (D (m * d)) ε
    (fun i => (KK) ((BlockShape.adjacentMerge (BlockShape.uniform m d hd) p hp).size i)) H c mc hA
    (fun i => D ((BlockShape.adjacentMerge (BlockShape.uniform m d hd) p hp).size i))
    (adjacentMerge_length_pos hd hp) (adjacentCoarseFamily hd hp (KK) H c ε D lam δ)
    (adjacentCoarseFamily_isIrreducible hd hp (KK) H c ε D lam hlam δ hδirr) hmd
    (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
    (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ (m * d))
    (fun i => kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ _)
  obtain ⟨X, f, hX, hf⟩ := exists_adjacent_tensor_embedding hd hp (KK) hn H c ε D hA lam hlam
    hlamω δ hδirr mB ω₂ hδ mc (fun _ => rfl) mᵢ (fun _ _ => rfl) m₀ (fun _ => rfl) ωA Aτ hAτ
  have hnot := not_isIrreducible_refinedCoveredInduction_adjacent hd hp (KK) hn H c ε D hA lam hlam
    hlamω hlamq a zf hzf hz δ mB ω₂ hδ mc mᵢ (fun _ _ => rfl) m₀ mI ωA Aτ hAτ X hX f hf
  have hIJ := kpUniform_roots_subset_adjacentMerge (m := m) hd hp
  rw [refinedCoveredInduction_isIrreducible_iff ((GG) (m * d)) (D (m * d)) hn
    (BlockShape.adjacentMerge (BlockShape.uniform m d hd) p hp)
    (BlockShape.adjacentRefinement (BlockShape.uniform m d hd) p hp) hIJ
    (kpRootShape_uniform_eq_adjacent_flatten hd hp)
    (kpRootShape_leviRootSubsetEquiv (m * d)
      (BlockShape.adjacentMerge (BlockShape.uniform m d hd) p hp)) X.obj] at hnot
  obtain ⟨X', hX', ⟨ι⟩⟩ := exists_tensor_of_rootShape_eq (KK) hn H c ε D hA
    (BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd))
    ((BlockShape.adjacentMerge (BlockShape.uniform m d hd) p hp).flatten
      (BlockShape.adjacentRefinement (BlockShape.uniform m d hd) p hp))
    (BlockShape.uniform m d hd) (kpRootShape_uniform_eq_adjacent_flatten hd hp)
    (kpRootShape_leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd))
    (adjacent_flatten_length_pos hd hp) hBI (adjacentFineFamily hd hp (KK) H c ε D lam) lam
    (heq_adjacentFineFamily hd hp (KK) H c ε D lam) m₀ mI ωA X hX
  obtain ⟨χ, hχ, ⟨ι2⟩⟩ := exists_twistIso_of_tensor_realizations (BlockShape.uniform m d hd) n
    ((GG) (m * d)) hn (D (m * d)) ε (fun i => (KK) ((BlockShape.uniform m d hd).size i)) H c mI hA
    (fun i => D ((BlockShape.uniform m d hd).size i)) hBI lam hlam hmd
    (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
    (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ (m * d))
    (fun i => kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ _) mτ ωA ωτ X' τ hX' hτ
  have h1 : ((kpLeviInduction.{u, u} ((GG) (m * d)) (D (m * d)) hn hIJ).obj
      (SmoothRep.pullback (kpShapeLeviEquiv ((GG) (m * d)) (D (m * d))
        (BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd))
        (kpRootShape_leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd)))
        ((coveredLeviDeterminantPowerTwist (BlockShape.uniform m d hd) n ((GG) (m * d)) (D (m * d))
          ε χ hχ).obj X').obj)).IsIrreducible :=
    SmoothRep.isIrreducible_of_iso ((kpLeviInduction.{u, u} ((GG) (m * d)) (D (m * d)) hn hIJ).mapIso
      ((SmoothRep.pullbackFunctor _).mapIso
        ((ObjectProperty.ι _).mapIso ι2))).symm hirrτ
  have h2 := (kpLeviInduction_isIrreducible_determinantPowerTwist_iff ((GG) (m * d)) (D (m * d)) hn ε
    hIJ (kpRootShape_leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd)) χ hχ X').mp h1
  exact hnot (SmoothRep.isIrreducible_of_iso
    ((kpLeviInduction.{u, u} ((GG) (m * d)) (D (m * d)) hn hIJ).mapIso ι.symm) h2)

end KPFamily

end Langlands.KazhdanPatterson
