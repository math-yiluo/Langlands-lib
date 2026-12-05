import Langlands.Covering.KazhdanPatterson.KPSocleComparisonShuffles
import Langlands.Covering.KazhdanPatterson.KPAdjacentReducibility
import Langlands.Covering.KazhdanPatterson.KPUniformTensorPermutation
import Langlands.Covering.KazhdanPatterson.CoveredLeviRealUnitarization
import Langlands.Covering.KazhdanPatterson.KPUniformBlockScalarRegularity

/-! # The socle of a regular Kazhdan–Patterson product and its comparison profiles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

section Generic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

set_option quotPrecheck false

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B
local notation "e₁" => kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv (m * d) B)

/-- The block conjugate of the pullback of a representation of the uniform covered Levi is the
pullback of its conjugate. -/
def kpUniformConjugatePullbackIso (g : Equiv.Perm (Fin m))
    (τ : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage B σ))
    (h : ∀ x : σ.Extension, x ∈ leviPreimage B σ ↔
      (kpUniformPermutationLift hd σ g)⁻¹ * x * kpUniformPermutationLift hd σ g ∈
        leviPreimage B σ) :
    letI := D.topology
    kpUniformWord hd σ D (SmoothRep.pullback (e₁) τ) g ≅
      SmoothRep.pullback (e₁) ((conjugationFunctor (kpUniformPermutationLift hd σ g) h).obj τ) := by
  letI : TopologicalSpace σ.Extension := D.topology
  refine SmoothRep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℂ τ) fun x => ?_)
  have hx : (e₁) (conjugationEquiv (kpUniformPermutationLift hd σ g)
      (kpUniformPermutationLift_normalizes_standard hd σ g) x) =
      conjugationEquiv (kpUniformPermutationLift hd σ g) h ((e₁) x) := by
    apply Subtype.ext
    rw [kpShapeLeviEquiv_val]
    change (kpUniformPermutationLift hd σ g)⁻¹ * (x : σ.Extension) * kpUniformPermutationLift hd σ g =
      (kpUniformPermutationLift hd σ g)⁻¹ * (((e₁) x : leviPreimage B σ) : σ.Extension) *
        kpUniformPermutationLift hd σ g
    rw [kpShapeLeviEquiv_val]
  apply LinearMap.ext
  intro v
  change τ.representation ((e₁) (conjugationEquiv (kpUniformPermutationLift hd σ g)
      (kpUniformPermutationLift_normalizes_standard hd σ g) x)) v =
    τ.representation (conjugationEquiv (kpUniformPermutationLift hd σ g) h ((e₁) x)) v
  rw [hx]

end Generic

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
  {m d : ℕ} (hd : 0 < d)

set_option quotPrecheck false

local notation "KK" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "GG" => fun s =>
  (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)

set_option maxHeartbeats 8000000 in
include hH hψ in
/-- **Reducibility of a reordered adjacent pair inside the intermediate covered Levi.** Let `τ` be
a metaplectic tensor product of the irreducible quasicuspidal genuine representations
`lam 0, …, lam (m-1)` (with central characters) on the uniform covered Levi, and let `g` be a block
permutation. Suppose a power of a lifted scalar acts on `lam (g p)` and `lam (g (p+1))` by distinct
scalars and a metaplectic tensor product of `(lam (g p), lam (g (p+1)))` on the uniform two-block
Levi of rank `2 d` has reducible normalized induction. Then the normalized induction of the block
conjugate `kpUniformWord _ g` of the pullback of `τ` to the covered Levi merging the blocks `p`
and `p+1` is reducible. -/
theorem not_isIrreducible_kpLeviInduction_conjugate_adjacentMerge {p : ℕ} (hp : p + 1 < m)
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
    (g : Equiv.Perm (Fin m))
    (hz : zf (g ⟨p, by omega⟩) ≠ zf (g ⟨p + 1, hp⟩))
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
      (fun j => lam (g ⟨p + j.val, by have := j.isLt; change j.val < 2 at this; omega⟩)) ω₂ τ₂)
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
        (kpUniform_roots_subset_adjacentMerge hd hp)).obj
      (kpUniformWord hd ((GG) (m * d)) (D (m * d))
        (SmoothRep.pullback (kpShapeLeviEquiv ((GG) (m * d)) (D (m * d))
          (BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd))
          (kpRootShape_leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd))) τ.obj) g)).IsIrreducible := by
  let : TopologicalSpace ((GG) (m * d)).Extension := (D (m * d)).topology
  have hk : 0 < m := by omega
  have hgl := kpUniformPermutationLift_normalizes hd ((GG) (m * d)) g
  have hτ'' := IsGenuineMetaplecticTensorProduct.uniform_permutation hd ((GG) (m * d)) (D (m * d))
    hn ε ((KK) d) H c mτ hA hk (D d) lam ωτ τ hτ g (kpUniformPermutationLift hd ((GG) (m * d)) g)
    (projection_kpUniformPermutationLift hd ((GG) (m * d)) g) hgl
  have h3 := not_isIrreducible_kpLeviInduction_adjacentMerge hζ H hH hn hA c hc ψ hψ ε D hd hp
    (fun i => lam (g i)) (fun i => hlam _) (fun i => hlamω _) (fun i => hlamq _) a
    (fun i => zf (g i)) (fun i => hzf _) hz mB ω₂ τ₂ hτ₂ hred mτ ωτ _ hτ''
  intro hirr
  apply h3
  exact SmoothRep.isIrreducible_of_iso
    ((kpLeviInduction.{u, u} ((GG) (m * d)) (D (m * d)) hn
      (kpUniform_roots_subset_adjacentMerge hd hp)).mapIso
        (kpUniformConjugatePullbackIso hd ((GG) (m * d)) (D (m * d)) g τ.obj hgl)) hirr

set_option maxHeartbeats 8000000 in
include hH hψ in
/-- **The socle of the comparison word.** Let `lam 0, …, lam (k+1)` be irreducible quasicuspidal
genuine representations of the Kazhdan–Patterson cover of rank `d`, each with a central character,
on which the `n`-th power `coverScalarPower _ n a` of a lifted scalar acts by pairwise distinct
scalars `zf i`. Let `τ` be a metaplectic tensor product of them on the uniform covered Levi with
`k + 2` blocks, and `A` its pullback to the covered standard Levi. Suppose that for `1 ≤ p ≤ k`
some metaplectic tensor product of `(lam p, lam (p+1))` on the uniform two-block Levi has
reducible normalized induction, and likewise for `(lam 0, lam (k+1))`. Then `A` has a regular
central character, its normalized induction to the whole cover has finite length and an
irreducible socle `V`, and every Jacquet profile of `V` is a comparison shuffle. -/
theorem exists_socle_isReducibilityComparisonShuffle {k : ℕ}
    (lam : Fin (k + 2) → KPFamilyRep (KK) H c ε D d)
    (hlam : ∀ i, letI := (D d).topology; (lam i).obj.IsIrreducible)
    (hlamω : ∀ i, ∃ ω : Subgroup.center ((GG) d).Extension →* ℂˣ,
      letI := (D d).topology;
      ∀ (z : Subgroup.center ((GG) d).Extension) (v : (lam i).obj),
        (lam i).obj.representation (z : ((GG) d).Extension) v = (ω z : ℂ) • v)
    (hlamq : ∀ i, letI := (D d).topology;
      IsKPQuasicuspidal ((GG) d) (D d) hn (lam i).obj.representation)
    (a : Fˣ) (zf : Fin (k + 2) → ℂ)
    (hzf : ∀ i, letI := (D d).topology; ∀ v : (lam i).obj,
      (lam i).obj.representation (coverScalarPower ((GG) d) n a) v = zf i • v)
    (hzinj : Function.Injective zf)
    (hadj2 : ∀ (p : ℕ) (hp : p + 1 < k + 2), 0 < p →
      ∃ (mB : NormalizedTwoCocycle.MapData
          (blockLeviCocycle (BlockShape.uniform 2 d hd)
            (fun i => (KK) ((BlockShape.uniform 2 d hd).size i)) H c)
          ((GG) (2 * d)) (MonoidHom.id _) ((BlockShape.uniform 2 d hd).leviEmbedding F))
        (ω₂ : Subgroup.center ((GG) (2 * d)).Extension →* ℂˣ)
        (τ₂ : letI := (D (2 * d)).topology;
          GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion (BlockShape.uniform 2 d hd)
            ((GG) (2 * d))) ε),
        IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 d hd) n ((GG) (2 * d)) hn
          (D (2 * d)) ε (fun i => (KK) ((BlockShape.uniform 2 d hd).size i)) H c mB hA
          (fun i => D ((BlockShape.uniform 2 d hd).size i)) Nat.zero_lt_two
          (fun j => lam ⟨p + j.val, by have := j.isLt; change j.val < 2 at this; omega⟩) ω₂ τ₂ ∧
        ¬ (letI := (D (2 * d)).topology;
          ((kpNormalizedInduction ((GG) (2 * d)) (D (2 * d)) hn ε
            (BlockShape.uniform 2 d hd)).obj τ₂).obj.IsIrreducible))
    (hpair2 :
      ∃ (mB : NormalizedTwoCocycle.MapData
          (blockLeviCocycle (BlockShape.uniform 2 d hd)
            (fun i => (KK) ((BlockShape.uniform 2 d hd).size i)) H c)
          ((GG) (2 * d)) (MonoidHom.id _) ((BlockShape.uniform 2 d hd).leviEmbedding F))
        (ω₂ : Subgroup.center ((GG) (2 * d)).Extension →* ℂˣ)
        (τ₂ : letI := (D (2 * d)).topology;
          GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion (BlockShape.uniform 2 d hd)
            ((GG) (2 * d))) ε),
        IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 d hd) n ((GG) (2 * d)) hn
          (D (2 * d)) ε (fun i => (KK) ((BlockShape.uniform 2 d hd).size i)) H c mB hA
          (fun i => D ((BlockShape.uniform 2 d hd).size i)) Nat.zero_lt_two
          (fun j => lam (reducibilityComparisonReorder k
            ⟨k + j.val, by have := j.isLt; change j.val < 2 at this; omega⟩)) ω₂ τ₂ ∧
        ¬ (letI := (D (2 * d)).topology;
          ((kpNormalizedInduction ((GG) (2 * d)) (D (2 * d)) hn ε
            (BlockShape.uniform 2 d hd)).obj τ₂).obj.IsIrreducible))
    (mτ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform (k + 2) d hd)
        (fun i => (KK) ((BlockShape.uniform (k + 2) d hd).size i)) H c)
      ((GG) ((k + 2) * d)) (MonoidHom.id _) ((BlockShape.uniform (k + 2) d hd).leviEmbedding F))
    (ωτ : Subgroup.center ((GG) ((k + 2) * d)).Extension →* ℂˣ)
    (τ : letI := (D ((k + 2) * d)).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion
        (BlockShape.uniform (k + 2) d hd) ((GG) ((k + 2) * d))) ε)
    (hτ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform (k + 2) d hd) n
      ((GG) ((k + 2) * d)) hn (D ((k + 2) * d)) ε
      (fun i => (KK) ((BlockShape.uniform (k + 2) d hd).size i)) H c mτ hA
      (fun i => D ((BlockShape.uniform (k + 2) d hd).size i)) (by change 0 < k + 2; omega)
      lam ωτ τ) :
    letI : TopologicalSpace ((GG) ((k + 2) * d)).Extension := (D ((k + 2) * d)).topology
    let A := SmoothRep.pullback (kpShapeLeviEquiv ((GG) ((k + 2) * d)) (D ((k + 2) * d))
      (BlockShape.leviRootSubsetEquiv ((k + 2) * d) (BlockShape.uniform (k + 2) d hd))
      (kpRootShape_leviRootSubsetEquiv ((k + 2) * d) (BlockShape.uniform (k + 2) d hd))) τ.obj
    ∃ (χ : Subgroup.center (kpStandardLevi ((GG) ((k + 2) * d))
        (BlockShape.leviRootSubsetEquiv ((k + 2) * d) (BlockShape.uniform (k + 2) d hd))) →* ℂˣ)
      (V : SmoothRep.{0, u, u} ℂ (kpStandardLevi ((GG) ((k + 2) * d)) Finset.univ)),
      (∀ (t : Subgroup.center (kpStandardLevi ((GG) ((k + 2) * d))
          (BlockShape.leviRootSubsetEquiv ((k + 2) * d) (BlockShape.uniform (k + 2) d hd))))
          (v : A), A.representation (t : kpStandardLevi _ _) v = (χ t : ℂ) • v) ∧
      IsKPUniformRegularCharacter hd ((GG) ((k + 2) * d)) χ ∧
      ((kpLeviInduction ((GG) ((k + 2) * d)) (D ((k + 2) * d)) hn
        (Finset.subset_univ _)).obj A).HasFiniteLength ∧
      IsIrreducibleSocle ((kpLeviInduction ((GG) ((k + 2) * d)) (D ((k + 2) * d)) hn
        (Finset.subset_univ _)).obj A).representation V.representation ∧
      ∀ e : Equiv.Perm (Fin (k + 2)),
        HasKPUniformProfile hd ((GG) ((k + 2) * d)) (D ((k + 2) * d)) hn A V e →
          IsReducibilityComparisonShuffle e := by
  let : TopologicalSpace ((GG) ((k + 2) * d)).Extension := (D ((k + 2) * d)).topology
  intro A
  have hB0 : 0 < (BlockShape.uniform (k + 2) d hd).length := by change 0 < k + 2; omega
  have hAirr : A.IsIrreducible :=
    (smoothPullback_isIrreducible_iff _ τ.obj).mpr hτ.1
  have hAc : IsKPStandardCuspidal ((GG) ((k + 2) * d)) (D ((k + 2) * d)) hn
      (BlockShape.leviRootSubsetEquiv ((k + 2) * d) (BlockShape.uniform (k + 2) d hd)) A :=
    isKPStandardCuspidal_pullback_of_tensor' (hn := hn) (H := H) (c := c) (ε := ε) (hA := hA)
      ((GG) ((k + 2) * d)) (D ((k + 2) * d))
      (BlockShape.leviRootSubsetEquiv ((k + 2) * d) (BlockShape.uniform (k + 2) d hd))
      (BlockShape.uniform (k + 2) d hd)
      (kpRootShape_leviRootSubsetEquiv ((k + 2) * d) (BlockShape.uniform (k + 2) d hd)) hB0
      (fun i => (KK) ((BlockShape.uniform (k + 2) d hd).size i)) mτ
      (fun i => D ((BlockShape.uniform (k + 2) d hd).size i)) lam (fun i => hlamq i) ωτ τ hτ
  obtain ⟨χ, -, hχ⟩ := exists_kpLeviCentralCharacter ((GG) ((k + 2) * d)) (D ((k + 2) * d)) hn
    (BlockShape.leviRootSubsetEquiv ((k + 2) * d) (BlockShape.uniform (k + 2) d hd)) A hAirr
  have hzτ : ∀ (i : Fin (k + 2)) (v : τ.obj),
      τ.obj.representation (coveredLeviBlockScalarPower (BlockShape.uniform (k + 2) d hd)
        ((GG) ((k + 2) * d)) (fun i => (KK) ((BlockShape.uniform (k + 2) d hd).size i)) H c mτ
          n i a) v = zf i • v := fun i =>
    hτ.blockScalarPower_action (BlockShape.uniform (k + 2) d hd) n ((GG) ((k + 2) * d)) hn
      (D ((k + 2) * d)) ε (fun i => (KK) ((BlockShape.uniform (k + 2) d hd).size i)) H c mτ hA
      (fun i => D ((BlockShape.uniform (k + 2) d hd).size i)) hB0 i a (zf i) (hzf i)
  have hreg : IsKPUniformRegularCharacter hd ((GG) ((k + 2) * d)) χ :=
    isKPUniformRegularCharacter_of_blockScalarPower_of_isIrreducible hd ((GG) ((k + 2) * d))
      (fun i => (KK) ((BlockShape.uniform (k + 2) d hd).size i)) H c mτ (D ((k + 2) * d))
      τ.obj hτ.1 a zf hzinj hzτ χ hχ
  obtain ⟨hfin, V, hV, -⟩ := kpUniformInduction_isIrreducibleSocle_of_regular hd
    ((GG) ((k + 2) * d)) (D ((k + 2) * d)) hn A hAirr hAc χ hχ hreg
  refine ⟨χ, V, hχ, hreg, hfin, hV, ?_⟩
  intro e he
  refine HasKPUniformProfile.isReducibilityComparisonShuffle hd ((GG) ((k + 2) * d))
    (D ((k + 2) * d)) hn A hAirr hAc χ hχ hreg hfin V hV ?_ ?_ e he
  · intro p hp hp0
    obtain ⟨mB, ω₂, τ₂, hτ₂, hred⟩ := hadj2 p hp hp0
    have hz : zf ⟨p, by omega⟩ ≠ zf ⟨p + 1, hp⟩ := by
      intro h
      have := congrArg Fin.val (hzinj h)
      simp at this
    exact not_isIrreducible_kpLeviInduction_adjacentMerge hζ H hH hn hA c hc ψ hψ ε D hd hp lam
      hlam hlamω hlamq a zf hzf hz mB ω₂ τ₂ hτ₂ hred mτ ωτ τ hτ
  · obtain ⟨mB, ω₂, τ₂, hτ₂, hred⟩ := hpair2
    have hk : k + 1 < k + 2 := by omega
    have hz : zf (reducibilityComparisonReorder k ⟨k, by omega⟩) ≠
        zf (reducibilityComparisonReorder k ⟨k + 1, hk⟩) := by
      intro h
      have h' := hzinj h
      rw [reducibilityComparisonReorder_apply_self, reducibilityComparisonReorder_apply_last] at h'
      exact absurd (congrArg Fin.val h') (by simp)
    exact not_isIrreducible_kpLeviInduction_conjugate_adjacentMerge hζ H hH hn hA c hc ψ hψ ε D hd
      hk lam hlam hlamω hlamq a zf hzf (reducibilityComparisonReorder k) hz mB ω₂ τ₂ hτ₂ hred mτ
      ωτ τ hτ

end KPFamily

end Langlands.KazhdanPatterson
