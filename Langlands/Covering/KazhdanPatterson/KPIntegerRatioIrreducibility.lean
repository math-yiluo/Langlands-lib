import Langlands.Covering.KazhdanPatterson.KPIntegerCoarseProduct
import Langlands.Covering.KazhdanPatterson.KPDescendingLineBlock
import Langlands.Covering.KazhdanPatterson.KPPositiveReducibilityPointComparison
import Langlands.Covering.KazhdanPatterson.KPAdjacentReducibility
import Langlands.Covering.KazhdanPatterson.KPComparisonProfileObstruction
import Langlands.Covering.KazhdanPatterson.RefinedCoveredTensorQuotient
import Langlands.Covering.KazhdanPatterson.RefinedCoverLeviFunctorIsos
import Langlands.Covering.KazhdanPatterson.KPLeviInductionUnitarity
import Langlands.Covering.KazhdanPatterson.KPSocleAdjacentOrder
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductUnitarity
import Langlands.Covering.KazhdanPatterson.KPTensorRealizations
import Langlands.Covering.KazhdanPatterson.CoverLeviFunctorBasics
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof
import Langlands.Representation.Classification.ArtinianSocleEmbedding
import Langlands.Representation.Classification.SupercuspidalSupport
import Langlands.Representation.Category.FiniteLengthHelpers
import Langlands.Representation.Filtration.ExactSmoothTransport

/-! # The integer ratio of two positive reducibility points -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

section Combinatorics

/-- At `a = k + 1` the mean of the comparison labels `k + 1, k, …, 1, 0` is `(k + 1) / 2`. -/
theorem reducibilityComparisonMean_integer (k : ℕ) :
    reducibilityComparisonMean k ((k : ℝ) + 1) = ((k : ℝ) + 1) / 2 := by
  unfold reducibilityComparisonMean
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The exponents `s k, s (k - 1), …, s` of the first block are centered at
`s · reducibilityComparisonMean k (k + 1)`. -/
theorem sum_kpIntegerFirstBlock_centered (s : ℝ) (k : ℕ) :
    ∑ i : Fin k, (s * (k : ℝ) - s * ((i : ℕ) : ℝ) -
      s * reducibilityComparisonMean k ((k : ℝ) + 1)) = 0 := by
  have h1 : ∑ i : Fin k, (s * (k : ℝ) - s * ((i : ℕ) : ℝ) -
        s * reducibilityComparisonMean k ((k : ℝ) + 1)) =
      ∑ i ∈ Finset.range k, (s * (k : ℝ) - s * (i : ℝ) -
        s * reducibilityComparisonMean k ((k : ℝ) + 1)) :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => s * (k : ℝ) - s * (i : ℝ) -
      s * reducibilityComparisonMean k ((k : ℝ) + 1)) k
  rw [h1, sum_range_descendingLine, reducibilityComparisonMean_integer]
  ring

/-- The exponents `s (k + 1), 0` of the second block are centered at
`s · reducibilityComparisonMean k (k + 1)`. -/
theorem sum_kpIntegerSecondBlock_centered (s : ℝ) (k : ℕ) :
    ∑ i : Fin 2, (s * ((k : ℝ) + 1) - s * ((k : ℝ) + 1) * ((i : ℕ) : ℝ) -
      s * reducibilityComparisonMean k ((k : ℝ) + 1)) = 0 := by
  rw [Fin.sum_univ_two, reducibilityComparisonMean_integer]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  ring

end Combinatorics

section Stages

/-- **Induction in stages of an embedding.** Let `I ⊆ K` be root subsets for a cover of rank `r`,
let `A` be a nonzero unitarizable smooth representation of the standard covered Levi of `K`, and
let `g` be an injective intertwiner from `A` into the normalized induction of `Y` from the standard
covered Levi of `I` to that of `K`. Then the normalized induction of `A` to the whole cover is
nonzero and unitarizable and embeds in the normalized induction of `Y` to the whole cover. -/
theorem exists_unitarizable_embedding_kpLeviInduction_univ {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) {I K : Finset (Fin (r - 1))}
    (hIK : I ⊆ K)
    (A : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)) [Nontrivial A]
    (hAu : letI : TopologicalSpace σ.Extension := D.topology
      IsUnitarizable A.representation)
    (Y : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (g : letI : TopologicalSpace σ.Extension := D.topology
      A ⟶ (kpLeviInduction.{u, u} σ D hn hIK).obj Y)
    (hg : letI : TopologicalSpace σ.Extension := D.topology
      Function.Injective (SmoothRep.hom g)) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ P : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ),
      Nontrivial P ∧ IsUnitarizable P.representation ∧
      ∃ j : P ⟶ (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj Y,
        Function.Injective (SmoothRep.hom j) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let IndU := kpLeviInduction.{u, u} σ D hn (Finset.subset_univ K)
  have hIndU := kpLeviInduction_mapsShortExactIntertwiners σ D hn (Finset.subset_univ K)
    ((kpLeviParabolicGeometry F r n σ D hn).2.2.1 K Finset.univ (Finset.subset_univ K))
  obtain ⟨st⟩ := (kpLeviParabolicStages F r n σ D hn).2 I K Finset.univ hIK
    (Finset.subset_univ K)
  refine ⟨IndU.obj A, nontrivial_kpLeviInduction_of_rank hn σ D (Finset.subset_univ K) A,
    kpLeviInduction_obj_isUnitarizable σ D hn (Finset.subset_univ K) A hAu,
    IndU.map g ≫ (st.app Y).hom, ?_⟩
  rw [SmoothRep.hom_comp]
  exact (SmoothRep.hom_hom_injective (st.app Y)).comp
    (ExactSmoothTransport.map_injective IndU hIndU g hg)

end Stages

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

set_option quotPrecheck false

local notation "KK" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "GG" => fun s =>
  (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)
local notation "ϖ" => LocalFieldData.uniformizerUnit (LocalFieldData.ofInstances F)

section Coarse

variable {k r : ℕ} (hk : 0 < k) (h : 0 < r)

local notation "Bc" => kpIntegerCoarseShape hk h
local notation "Sc" => kpIntegerCoarseRefinement hk h

omit [NeZero n] in
/-- The family on the two blocks of `kpIntegerCoarseShape`: `π₁` on the block of size `k r` and
`π₂` on the block of size `2 r`. -/
def kpIntegerCoarseFamily (π₁ : KPFamilyRep (KK) H c ε D (k * r))
    (π₂ : KPFamilyRep (KK) H c ε D (2 * r)) (i : Fin (Bc).length) :
    KPFamilyRep (KK) H c ε D ((Bc).size i) :=
  blockPairFamily (T := KPFamilyRep (KK) H c ε D) (N := (k + 2) * r) (Nat.mul_pos hk h)
    (Nat.mul_pos Nat.zero_lt_two h) (by ring) π₁ π₂ i

omit [NeZero n] in
/-- A property of representations of the cover family holds for every factor of
`kpIntegerCoarseFamily` if it holds for both factors. -/
theorem kpIntegerCoarseFamily_forall (P : ∀ s, KPFamilyRep (KK) H c ε D s → Prop)
    (π₁ : KPFamilyRep (KK) H c ε D (k * r)) (π₂ : KPFamilyRep (KK) H c ε D (2 * r))
    (h₁ : P (k * r) π₁) (h₂ : P (2 * r) π₂) (i : Fin (Bc).length) :
    P ((Bc).size i) (kpIntegerCoarseFamily H hn hA c hc ψ ε D hk h π₁ π₂ i) := by
  obtain ⟨_ | _ | j, hj⟩ := i
  · exact h₁
  · exact h₂
  · exact absurd hj (by change ¬ j + 1 + 1 < 2; omega)

/-- **Inner tensors of the coarse integer family.** Suppose that the normalized Jacquet module of
`π₁` along the uniform shape with `k` blocks of size `r` is a metaplectic tensor product of the
descending line `ρ ν ^ (s k), …, ρ ν ^ s`, and that of `π₂` along the uniform shape with `2`
blocks is a metaplectic tensor product of `ρ ν ^ (s (k + 1)), ρ`. Then in each coarse block, the
normalized Jacquet module of the coarse factor along the refinement is a metaplectic tensor product
of the nested factors of `kpIntegerFineFamily`, for any comparisons. -/
theorem exists_kpIntegerCoarse_inner_tensor (ρ : KPFamilyRep (KK) H c ε D r) (s : ℝ)
    (π₁ : KPFamilyRep (KK) H c ε D (k * r))
    (ω₁ : Subgroup.center ((GG) (k * r)).Extension →* ℂˣ)
    (h₁ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform k r h) n ((GG) (k * r)) hn
      (D (k * r)) ε (fun i => (KK) ((BlockShape.uniform k r h).size i)) H c
      (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos hk h)
        (BlockShape.uniform k r h)) hA
      (fun i => D ((BlockShape.uniform k r h).size i)) hk
      (fun i => kpLineTwist H hn hA c hc ψ ε D (s * (k : ℝ) - s * ((i : ℕ) : ℝ)) ρ) ω₁
      ((kpNormalizedJacquet ((GG) (k * r)) (D (k * r)) hn ε (BlockShape.uniform k r h)).obj π₁))
    (π₂ : KPFamilyRep (KK) H c ε D (2 * r))
    (ω₂ : Subgroup.center ((GG) (2 * r)).Extension →* ℂˣ)
    (h₂ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 r h) n ((GG) (2 * r)) hn
      (D (2 * r)) ε (fun i => (KK) ((BlockShape.uniform 2 r h).size i)) H c
      (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos Nat.zero_lt_two h)
        (BlockShape.uniform 2 r h)) hA
      (fun i => D ((BlockShape.uniform 2 r h).size i)) Nat.zero_lt_two
      (fun i => kpLineTwist H hn hA c hc ψ ε D
        (s * ((k : ℝ) + 1) - s * ((k : ℝ) + 1) * ((i : ℕ) : ℝ)) ρ) ω₂
      ((kpNormalizedJacquet ((GG) (2 * r)) (D (2 * r)) hn ε (BlockShape.uniform 2 r h)).obj π₂))
    (mᵢ : ∀ i, NormalizedTwoCocycle.MapData
      (blockLeviCocycle ((Sc) i) (fun j => (KK) (((Sc) i).size j)) H c)
      ((GG) ((Bc).size i)) (MonoidHom.id _) (((Sc) i).leviEmbedding F))
    (i : Fin (Bc).length) :
    ∃ ω' : Subgroup.center ((GG) ((Bc).size i)).Extension →* ℂˣ,
      IsGenuineMetaplecticTensorProduct ((Sc) i) n ((GG) ((Bc).size i)) hn (D ((Bc).size i)) ε
        (fun j => (KK) (((Sc) i).size j)) H c (mᵢ i) hA (fun j => D (((Sc) i).size j))
        (kpIntegerCoarseRefinement_length_pos hk h i)
        (nestedRankRep (Bc) (Sc) (KK) H c ε D (kpIntegerFineFamily H hn hA c hc ψ ε D hk h ρ s) i)
        ω'
        ((kpNormalizedJacquet ((GG) ((Bc).size i)) (D ((Bc).size i)) hn ε ((Sc) i)).obj
          (kpIntegerCoarseFamily H hn hA c hc ψ ε D hk h π₁ π₂ i)) := by
  obtain ⟨_ | _ | j, hj⟩ := i
  · exact exists_isGenuineMetaplecticTensorProduct_of_heq_uniform (KK) hn H c ε D hA h hk
      (s := (Bc).size ⟨0, hj⟩) rfl ((Sc) ⟨0, hj⟩) HEq.rfl (mᵢ ⟨0, hj⟩)
      (kpIntegerCoarseRefinement_length_pos hk h ⟨0, hj⟩) _ _
      (heq_nested_kpIntegerFineFamily_zero H hn hA c hc ψ ε D hk h ρ s)
      (kpIntegerCoarseFamily H hn hA c hc ψ ε D hk h π₁ π₂ ⟨0, hj⟩) π₁ HEq.rfl _ ω₁ h₁
  · exact exists_isGenuineMetaplecticTensorProduct_of_heq_uniform (KK) hn H c ε D hA h
      Nat.zero_lt_two (s := (Bc).size ⟨0 + 1, hj⟩) rfl ((Sc) ⟨0 + 1, hj⟩) HEq.rfl
      (mᵢ ⟨0 + 1, hj⟩) (kpIntegerCoarseRefinement_length_pos hk h ⟨0 + 1, hj⟩) _ _
      (heq_nested_kpIntegerFineFamily_one H hn hA c hc ψ ε D hk h ρ s)
      (kpIntegerCoarseFamily H hn hA c hc ψ ε D hk h π₁ π₂ ⟨0 + 1, hj⟩) π₂ HEq.rfl _ ω₂ h₂
  · exact absurd hj (by change ¬ j + 1 + 1 < 2; omega)

end Coarse

section Product

set_option maxHeartbeats 8000000 in
include hH hψ in
/-- **The coarse tensor embeds in the induction of the reordered integer comparison word.** Let
`π₁` and `π₂` be irreducible genuine representations of the Kazhdan–Patterson covers of ranks
`k r` and `2 r` whose normalized Jacquet modules along the uniform shapes are metaplectic tensor
products of the descending lines `ρ ν ^ (s k), …, ρ ν ^ s` and `ρ ν ^ (s (k + 1)), ρ`, and let `Aτ`
be a metaplectic tensor product of `(π₁, π₂)` on the shape `(k r, 2 r)`. Then some metaplectic
tensor product `X'` of the reordered integer comparison word on the uniform shape with `k + 2`
blocks has the property that the transport of `Aτ` to the standard covered Levi of `(k r, 2 r)`
embeds in the normalized induction of the transport of `X'`. -/
theorem exists_kpIntegerCoarse_fine_embedding {r : ℕ} (h : 0 < r) {k : ℕ} (hk : 0 < k)
    (ρ : KPFamilyRep (KK) H c ε D r) (s : ℝ)
    (π₁ : KPFamilyRep (KK) H c ε D (k * r))
    (ω₁ : Subgroup.center ((GG) (k * r)).Extension →* ℂˣ)
    (h₁ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform k r h) n ((GG) (k * r)) hn
      (D (k * r)) ε (fun i => (KK) ((BlockShape.uniform k r h).size i)) H c
      (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos hk h)
        (BlockShape.uniform k r h)) hA
      (fun i => D ((BlockShape.uniform k r h).size i)) hk
      (fun i => kpLineTwist H hn hA c hc ψ ε D (s * (k : ℝ) - s * ((i : ℕ) : ℝ)) ρ) ω₁
      ((kpNormalizedJacquet ((GG) (k * r)) (D (k * r)) hn ε (BlockShape.uniform k r h)).obj π₁))
    (π₂ : KPFamilyRep (KK) H c ε D (2 * r))
    (ω₂ : Subgroup.center ((GG) (2 * r)).Extension →* ℂˣ)
    (h₂ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 r h) n ((GG) (2 * r)) hn
      (D (2 * r)) ε (fun i => (KK) ((BlockShape.uniform 2 r h).size i)) H c
      (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos Nat.zero_lt_two h)
        (BlockShape.uniform 2 r h)) hA
      (fun i => D ((BlockShape.uniform 2 r h).size i)) Nat.zero_lt_two
      (fun i => kpLineTwist H hn hA c hc ψ ε D
        (s * ((k : ℝ) + 1) - s * ((k : ℝ) + 1) * ((i : ℕ) : ℝ)) ρ) ω₂
      ((kpNormalizedJacquet ((GG) (2 * r)) (D (2 * r)) hn ε (BlockShape.uniform 2 r h)).obj π₂))
    (hπc : ∀ i, letI := (D ((kpIntegerCoarseShape hk h).size i)).topology;
      (kpIntegerCoarseFamily H hn hA c hc ψ ε D hk h π₁ π₂ i).obj.IsIrreducible)
    (ωA : Subgroup.center ((GG) ((k + 2) * r)).Extension →* ℂˣ)
    (Aτ : letI := (D ((k + 2) * r)).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion (kpIntegerCoarseShape hk h)
        ((GG) ((k + 2) * r))) ε)
    (hAτ : IsGenuineMetaplecticTensorProduct (kpIntegerCoarseShape hk h) n ((GG) ((k + 2) * r))
      hn (D ((k + 2) * r)) ε (fun i => (KK) ((kpIntegerCoarseShape hk h).size i)) H c
      (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos (by omega) h)
        (kpIntegerCoarseShape hk h)) hA
      (fun i => D ((kpIntegerCoarseShape hk h).size i)) Nat.zero_lt_two
      (kpIntegerCoarseFamily H hn hA c hc ψ ε D hk h π₁ π₂) ωA Aτ) :
    letI : TopologicalSpace ((GG) ((k + 2) * r)).Extension := (D ((k + 2) * r)).topology
    ∃ (X' : KPGenuineLeviSmoothRep.{u, u} ((GG) ((k + 2) * r)) (D ((k + 2) * r)).topology ε
        (BlockShape.uniform (k + 2) r h)),
      IsGenuineMetaplecticTensorProduct (BlockShape.uniform (k + 2) r h) n ((GG) ((k + 2) * r))
        hn (D ((k + 2) * r)) ε (fun i => (KK) ((BlockShape.uniform (k + 2) r h).size i)) H c
        (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos (by omega) h)
          (BlockShape.uniform (k + 2) r h)) hA
        (fun i => D ((BlockShape.uniform (k + 2) r h).size i)) (by change 0 < k + 2; omega)
        (fun j => comparisonWordFamily H hn hA c hc ψ ε D ρ s k ((k : ℝ) + 1)
          (reducibilityComparisonReorder k j)) ωA X' ∧
      ∃ g : SmoothRep.pullback (kpShapeLeviEquiv ((GG) ((k + 2) * r)) (D ((k + 2) * r))
            (BlockShape.leviRootSubsetEquiv ((k + 2) * r) (kpIntegerCoarseShape hk h))
            (kpRootShape_leviRootSubsetEquiv ((k + 2) * r) (kpIntegerCoarseShape hk h))) Aτ.obj ⟶
          (kpLeviInduction.{u, u} ((GG) ((k + 2) * r)) (D ((k + 2) * r)) hn
            (kpIntegerCoarse_roots_subset hk h)).obj
          (SmoothRep.pullback (kpShapeLeviEquiv ((GG) ((k + 2) * r)) (D ((k + 2) * r))
            (BlockShape.leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h))
            (kpRootShape_leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h)))
            X'.obj),
        Function.Injective (SmoothRep.hom g) := by
  let : TopologicalSpace ((GG) ((k + 2) * r)).Extension := (D ((k + 2) * r)).topology
  have hN : 0 < (k + 2) * r := Nat.mul_pos (by omega) h
  have hC : 0 < ((kpIntegerCoarseShape hk h).flatten (kpIntegerCoarseRefinement hk h)).length := by
    rw [kpIntegerCoarse_flatten_length hk h]
    omega
  have hIn := exists_kpIntegerCoarse_inner_tensor hζ H hH hn hA c hc ψ hψ ε D hk h ρ s π₁ ω₁ h₁
    π₂ ω₂ h₂ (fun i => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ
      ((kpIntegerCoarseShape hk h).positive i) (kpIntegerCoarseRefinement hk h i))
  choose ωᵢ hInner using hIn
  obtain ⟨X, f, hX, hf⟩ := exists_refinedCoveredInduction_tensor_embedding
    (kpIntegerCoarseShape hk h) (kpIntegerCoarseRefinement hk h) (KK) hn H c ε D
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hN (kpIntegerCoarseShape hk h))
    (fun i => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ
      ((kpIntegerCoarseShape hk h).positive i) (kpIntegerCoarseRefinement hk h i))
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hN
      ((kpIntegerCoarseShape hk h).flatten (kpIntegerCoarseRefinement hk h)))
    Nat.zero_lt_two (kpIntegerCoarseRefinement_length_pos hk h) hC
    (kpIntegerCoarseFamily H hn hA c hc ψ ε D hk h π₁ π₂) Aτ
    (kpIntegerFineFamily H hn hA c hc ψ ε D hk h ρ s) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) ωA hπc hAτ ωᵢ hInner
  have hU := kpRootShape_leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h)
  have hC₀ : kpRootShape ((k + 2) * r)
      (BlockShape.leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h)) =
      (kpIntegerCoarseShape hk h).flatten (kpIntegerCoarseRefinement hk h) :=
    hU.trans (kpIntegerCoarse_flatten_eq hk h).symm
  obtain ⟨X', hX', ⟨ιX⟩⟩ := exists_tensor_of_rootShape_eq (KK) hn H c ε D hA
    (BlockShape.leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h))
    ((kpIntegerCoarseShape hk h).flatten (kpIntegerCoarseRefinement hk h))
    (BlockShape.uniform (k + 2) r h) hC₀ hU hC (by change 0 < k + 2; omega)
    (kpIntegerFineFamily H hn hA c hc ψ ε D hk h ρ s) _
    (heq_kpIntegerFineFamily H hn hA c hc ψ ε D hk h ρ s) _
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hN (BlockShape.uniform (k + 2) r h))
    ωA X hX
  let IndK := kpLeviInduction.{u, u} ((GG) ((k + 2) * r)) (D ((k + 2) * r)) hn
    (kpIntegerCoarse_roots_subset hk h)
  refine ⟨X', hX', (SmoothRep.pullbackFunctor (kpShapeLeviEquiv ((GG) ((k + 2) * r))
      (D ((k + 2) * r)) (BlockShape.leviRootSubsetEquiv ((k + 2) * r) (kpIntegerCoarseShape hk h))
      (kpRootShape_leviRootSubsetEquiv ((k + 2) * r) (kpIntegerCoarseShape hk h)))).map f ≫
    (refinedCoveredInductionKPLeviIso ((GG) ((k + 2) * r)) (D ((k + 2) * r)) hn
      (kpIntegerCoarseShape hk h) (kpIntegerCoarseRefinement hk h)
      (kpIntegerCoarse_roots_subset hk h) hC₀
      (kpRootShape_leviRootSubsetEquiv ((k + 2) * r) (kpIntegerCoarseShape hk h)) X.obj).hom ≫
    IndK.map ιX.hom, ?_⟩
  intro x y hxy
  apply hf
  apply SmoothRep.hom_hom_injective (refinedCoveredInductionKPLeviIso ((GG) ((k + 2) * r))
    (D ((k + 2) * r)) hn (kpIntegerCoarseShape hk h) (kpIntegerCoarseRefinement hk h)
    (kpIntegerCoarse_roots_subset hk h) hC₀
    (kpRootShape_leviRootSubsetEquiv ((k + 2) * r) (kpIntegerCoarseShape hk h)) X.obj)
  apply SmoothRep.hom_hom_injective (IndK.mapIso ιX)
  exact hxy

set_option maxHeartbeats 8000000 in
include hH hψ in
/-- **The unitarizable product of two unitarizable descending lines.** In the situation of
`exists_kpIntegerCoarse_fine_embedding`, let `π₁` and `π₂` also be admissible and unitarizable.
Then some metaplectic tensor product `X'` of the reordered integer comparison word on the uniform
shape with `k + 2` blocks admits an injective intertwiner from a nonzero unitarizable
representation `P` of the cover of rank `(k + 2) r` into the normalized induction of `X'`. -/
theorem exists_unitarizable_kpIntegerProduct_embedding_of_blocks {r : ℕ} (h : 0 < r) {k : ℕ}
    (hk : 0 < k) (ρ : KPFamilyRep (KK) H c ε D r) (s : ℝ)
    (π₁ : KPFamilyRep (KK) H c ε D (k * r))
    (ω₁ : Subgroup.center ((GG) (k * r)).Extension →* ℂˣ)
    (h₁irr : letI := (D (k * r)).topology; π₁.obj.IsIrreducible)
    (h₁adm : letI := (D (k * r)).topology; π₁.obj.IsAdmissible)
    (h₁unit : letI := (D (k * r)).topology; IsUnitarizable π₁.obj.representation)
    (h₁ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform k r h) n ((GG) (k * r)) hn
      (D (k * r)) ε (fun i => (KK) ((BlockShape.uniform k r h).size i)) H c
      (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos hk h)
        (BlockShape.uniform k r h)) hA
      (fun i => D ((BlockShape.uniform k r h).size i)) hk
      (fun i => kpLineTwist H hn hA c hc ψ ε D (s * (k : ℝ) - s * ((i : ℕ) : ℝ)) ρ) ω₁
      ((kpNormalizedJacquet ((GG) (k * r)) (D (k * r)) hn ε (BlockShape.uniform k r h)).obj π₁))
    (π₂ : KPFamilyRep (KK) H c ε D (2 * r))
    (ω₂ : Subgroup.center ((GG) (2 * r)).Extension →* ℂˣ)
    (h₂irr : letI := (D (2 * r)).topology; π₂.obj.IsIrreducible)
    (h₂adm : letI := (D (2 * r)).topology; π₂.obj.IsAdmissible)
    (h₂unit : letI := (D (2 * r)).topology; IsUnitarizable π₂.obj.representation)
    (h₂ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 r h) n ((GG) (2 * r)) hn
      (D (2 * r)) ε (fun i => (KK) ((BlockShape.uniform 2 r h).size i)) H c
      (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos Nat.zero_lt_two h)
        (BlockShape.uniform 2 r h)) hA
      (fun i => D ((BlockShape.uniform 2 r h).size i)) Nat.zero_lt_two
      (fun i => kpLineTwist H hn hA c hc ψ ε D
        (s * ((k : ℝ) + 1) - s * ((k : ℝ) + 1) * ((i : ℕ) : ℝ)) ρ) ω₂
      ((kpNormalizedJacquet ((GG) (2 * r)) (D (2 * r)) hn ε (BlockShape.uniform 2 r h)).obj π₂)) :
    letI : TopologicalSpace ((GG) ((k + 2) * r)).Extension := (D ((k + 2) * r)).topology
    ∃ (ωA : Subgroup.center ((GG) ((k + 2) * r)).Extension →* ℂˣ)
      (X' : KPGenuineLeviSmoothRep.{u, u} ((GG) ((k + 2) * r)) (D ((k + 2) * r)).topology ε
        (BlockShape.uniform (k + 2) r h)),
      IsGenuineMetaplecticTensorProduct (BlockShape.uniform (k + 2) r h) n ((GG) ((k + 2) * r))
        hn (D ((k + 2) * r)) ε (fun i => (KK) ((BlockShape.uniform (k + 2) r h).size i)) H c
        (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos (by omega) h)
          (BlockShape.uniform (k + 2) r h)) hA
        (fun i => D ((BlockShape.uniform (k + 2) r h).size i)) (by change 0 < k + 2; omega)
        (fun j => comparisonWordFamily H hn hA c hc ψ ε D ρ s k ((k : ℝ) + 1)
          (reducibilityComparisonReorder k j)) ωA X' ∧
      ∃ P : SmoothRep.{0, u, u} ℂ (kpStandardLevi ((GG) ((k + 2) * r)) Finset.univ),
        Nontrivial P ∧ IsUnitarizable P.representation ∧
        ∃ j : P ⟶ (kpLeviInduction.{u, u} ((GG) ((k + 2) * r)) (D ((k + 2) * r)) hn
            (Finset.subset_univ _)).obj
          (SmoothRep.pullback (kpShapeLeviEquiv ((GG) ((k + 2) * r)) (D ((k + 2) * r))
            (BlockShape.leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h))
            (kpRootShape_leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h)))
            X'.obj),
          Function.Injective (SmoothRep.hom j) := by
  let : TopologicalSpace ((GG) ((k + 2) * r)).Extension := (D ((k + 2) * r)).topology
  have hN : 0 < (k + 2) * r := Nat.mul_pos (by omega) h
  have hπc : ∀ i, letI := (D ((kpIntegerCoarseShape hk h).size i)).topology;
      (kpIntegerCoarseFamily H hn hA c hc ψ ε D hk h π₁ π₂ i).obj.IsIrreducible :=
    kpIntegerCoarseFamily_forall H hn hA c hc ψ ε D hk h
      (fun s π => letI := (D s).topology; π.obj.IsIrreducible) π₁ π₂ h₁irr h₂irr
  have hπca : ∀ i, letI := (D ((kpIntegerCoarseShape hk h).size i)).topology;
      (kpIntegerCoarseFamily H hn hA c hc ψ ε D hk h π₁ π₂ i).obj.IsAdmissible :=
    kpIntegerCoarseFamily_forall H hn hA c hc ψ ε D hk h
      (fun s π => letI := (D s).topology; π.obj.IsAdmissible) π₁ π₂ h₁adm h₂adm
  have hπcu : ∀ i, letI := (D ((kpIntegerCoarseShape hk h).size i)).topology;
      IsUnitarizable (kpIntegerCoarseFamily H hn hA c hc ψ ε D hk h π₁ π₂ i).obj.representation :=
    kpIntegerCoarseFamily_forall H hn hA c hc ψ ε D hk h
      (fun s π => letI := (D s).topology; IsUnitarizable π.obj.representation) π₁ π₂ h₁unit
      h₂unit
  obtain ⟨ωA, Aτ, hAτ⟩ := exists_isGenuineMetaplecticTensorProduct_some_centralCharacter
    (kpIntegerCoarseShape hk h) n ((GG) ((k + 2) * r)) hn (D ((k + 2) * r)) ε
    (fun i => (KK) ((kpIntegerCoarseShape hk h).size i)) H c
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hN (kpIntegerCoarseShape hk h)) hA
    (fun i => D ((kpIntegerCoarseShape hk h).size i)) Nat.zero_lt_two
    (kpIntegerCoarseFamily H hn hA c hc ψ ε D hk h π₁ π₂) hπc hN
    (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
    (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ ((k + 2) * r))
    (fun i => kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ _)
  obtain ⟨-, hAu⟩ := IsGenuineMetaplecticTensorProduct.admissible_and_isUnitarizable
    (kpIntegerCoarseShape hk h) n ((GG) ((k + 2) * r)) hn (D ((k + 2) * r)) ε
    (fun i => (KK) ((kpIntegerCoarseShape hk h).size i)) H c
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hN (kpIntegerCoarseShape hk h)) hA
    (fun i => D ((kpIntegerCoarseShape hk h).size i)) Nat.zero_lt_two
    (kpIntegerCoarseFamily H hn hA c hc ψ ε D hk h π₁ π₂) hπca hπcu ωA Aτ hAτ
  obtain ⟨X', hX', g, hg⟩ := exists_kpIntegerCoarse_fine_embedding hζ H hH hn hA c hc ψ hψ ε D h
    hk ρ s π₁ ω₁ h₁ π₂ ω₂ h₂ hπc ωA Aτ hAτ
  have hAnt : Nontrivial Aτ.obj := by
    let : Aτ.obj.representation.IsIrreducible := hAτ.1
    exact IsSimpleModule.nontrivial
      (MonoidAlgebra ℂ (leviPreimage (kpIntegerCoarseShape hk h) ((GG) ((k + 2) * r))))
      Aτ.obj.representation.asModule
  let A₀ := SmoothRep.pullback (kpShapeLeviEquiv ((GG) ((k + 2) * r)) (D ((k + 2) * r))
    (BlockShape.leviRootSubsetEquiv ((k + 2) * r) (kpIntegerCoarseShape hk h))
    (kpRootShape_leviRootSubsetEquiv ((k + 2) * r) (kpIntegerCoarseShape hk h))) Aτ.obj
  have hA₀nt : Nontrivial A₀ := hAnt
  obtain ⟨P, hP, hPu, j, hj⟩ := exists_unitarizable_embedding_kpLeviInduction_univ
    ((GG) ((k + 2) * r)) (D ((k + 2) * r)) hn (kpIntegerCoarse_roots_subset hk h) A₀
    (hAu.comp _) _ g hg
  exact ⟨ωA, X', hX', P, hP, hPu, j, hj⟩

set_option maxHeartbeats 8000000 in
include hH hψ in
/-- **The unitarizable product at an integer ratio.** Let `ρ` be an irreducible quasicuspidal
genuine representation of the Kazhdan–Patterson cover of rank `r > 0` with a central character
`χ₀` of norm `|det| ^ (-s (k + 1) / 2)`, and suppose `s > 0` and `s (k + 1)` are reducibility points
of `ρ` (some metaplectic tensor products of `(ρ, ρ ν ^ s)` and of `(ρ, ρ ν ^ (s (k + 1)))` have
reducible normalized induction). Then some metaplectic tensor product `X'` of the reordered integer
comparison word `ρ ν ^ (s k), …, ρ ν ^ s, ρ ν ^ (s (k + 1)), ρ` on the uniform shape with `k + 2`
blocks admits an injective intertwiner from a nonzero unitarizable representation `P` of the
cover of rank `(k + 2) r` into the normalized induction of `X'`. The representation `P` is the
normalized induction of a unitarizable metaplectic tensor product on the shape `(k r, 2 r)` of the
unitarizable socles of the two descending lines. -/
theorem exists_unitarizable_kpIntegerProduct_embedding {r : ℕ} (h : 0 < r) {k : ℕ} (hk : 0 < k)
    (ρ : KPFamilyRep (KK) H c ε D r) (hirr : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal ((GG) r) (D r) hn ρ.obj.representation)
    (χ₀ : Subgroup.center ((GG) r).Extension →* ℂˣ)
    (hχ₀ : letI := (D r).topology; ρ.obj.HasCentralCharacter χ₀) {s : ℝ}
    (hnorm₀ : ∀ z, ‖(χ₀ z : ℂ)‖ = (LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) z) : F)) ^
        (-(s * reducibilityComparisonMean k ((k : ℝ) + 1))))
    (hs : 0 < s)
    (hred : HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h)
      Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h ρ
        (kpLineTwist H hn hA c hc ψ ε D s ρ)))
    (hred' : HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h)
      Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h ρ
        (kpLineTwist H hn hA c hc ψ ε D (s * ((k : ℝ) + 1)) ρ))) :
    letI : TopologicalSpace ((GG) ((k + 2) * r)).Extension := (D ((k + 2) * r)).topology
    ∃ (ωA : Subgroup.center ((GG) ((k + 2) * r)).Extension →* ℂˣ)
      (X' : KPGenuineLeviSmoothRep.{u, u} ((GG) ((k + 2) * r)) (D ((k + 2) * r)).topology ε
        (BlockShape.uniform (k + 2) r h)),
      IsGenuineMetaplecticTensorProduct (BlockShape.uniform (k + 2) r h) n ((GG) ((k + 2) * r))
        hn (D ((k + 2) * r)) ε (fun i => (KK) ((BlockShape.uniform (k + 2) r h).size i)) H c
        (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos (by omega) h)
          (BlockShape.uniform (k + 2) r h)) hA
        (fun i => D ((BlockShape.uniform (k + 2) r h).size i)) (by change 0 < k + 2; omega)
        (fun j => comparisonWordFamily H hn hA c hc ψ ε D ρ s k ((k : ℝ) + 1)
          (reducibilityComparisonReorder k j)) ωA X' ∧
      ∃ P : SmoothRep.{0, u, u} ℂ (kpStandardLevi ((GG) ((k + 2) * r)) Finset.univ),
        Nontrivial P ∧ IsUnitarizable P.representation ∧
        ∃ j : P ⟶ (kpLeviInduction.{u, u} ((GG) ((k + 2) * r)) (D ((k + 2) * r)) hn
            (Finset.subset_univ _)).obj
          (SmoothRep.pullback (kpShapeLeviEquiv ((GG) ((k + 2) * r)) (D ((k + 2) * r))
            (BlockShape.leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h))
            (kpRootShape_leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h)))
            X'.obj),
          Function.Injective (SmoothRep.hom j) := by
  let c₀ := s * reducibilityComparisonMean k ((k : ℝ) + 1)
  -- the two descending lines and their unitarizable socles
  obtain ⟨π₁, ω₁, h₁irr, h₁adm, h₁unit, h₁⟩ := exists_unitarizable_descendingLine_block hζ H hH
    hn hA c hc ψ hψ ε D h hk ρ hirr hq χ₀ hχ₀ c₀ hnorm₀ hs hred (s * (k : ℝ))
    (sum_kpIntegerFirstBlock_centered s k)
  obtain ⟨π₂, ω₂, h₂irr, h₂adm, h₂unit, h₂⟩ := exists_unitarizable_descendingLine_block hζ H hH
    hn hA c hc ψ hψ ε D h Nat.zero_lt_two ρ hirr hq χ₀ hχ₀ c₀ hnorm₀
    (mul_pos hs (by positivity)) hred' (s * ((k : ℝ) + 1))
    (sum_kpIntegerSecondBlock_centered s k)
  exact exists_unitarizable_kpIntegerProduct_embedding_of_blocks hζ H hH hn hA c hc ψ hψ ε D h hk
    ρ s π₁ ω₁ h₁irr h₁adm h₁unit h₁ π₂ ω₂ h₂irr h₂adm h₂unit h₂

end Product

section Integer

set_option maxHeartbeats 8000000 in
include hH hψ in
/-- **No two positive reducibility points with integer ratio.** Let `ρ` be an irreducible
quasicuspidal genuine representation of the Kazhdan–Patterson cover of rank `r > 0`, and let `k`
be a positive integer. Then `s` and `s (k + 1)` are not both positive reducibility points of
`ρ`. -/
theorem false_of_integer_reducibility_ratio {r : ℕ} (h : 0 < r)
    (ρ : KPFamilyRep (KK) H c ε D r) (hirr : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal ((GG) r) (D r) hn ρ.obj.representation)
    {s : ℝ} {k : ℕ} (hk : 0 < k)
    (hpt : IsKPPositiveReducibilityPoint H hn hA c hc ψ ε D h ρ s)
    (hpt' : IsKPPositiveReducibilityPoint H hn hA c hc ψ ε D h ρ (s * ((k : ℝ) + 1))) :
    False := by
  obtain ⟨hs, hred⟩ := hpt
  obtain ⟨-, hred'⟩ := hpt'
  let : TopologicalSpace ((GG) r).Extension := (D r).topology
  let B := BlockShape.uniform (k + 2) r h
  let N := (k + 2) * r
  let : TopologicalSpace ((GG) N).Extension := (D N).topology
  have hN : 0 < N := Nat.mul_pos (by omega) h
  -- centering
  obtain ⟨t, χ₀, hχ₀, hnorm₀⟩ := exists_kpLineTwist_centralCharacter_norm H hn hA c hc ψ ε D h ρ
    hirr (-(s * reducibilityComparisonMean k ((k : ℝ) + 1)))
  let ρ₀ := kpLineTwist H hn hA c hc ψ ε D t ρ
  have hirr₀ : ρ₀.obj.IsIrreducible :=
    (kpRealPowerTwist_isIrreducible_iff (inl ((GG) r)) (projection ((GG) r))
      (D r).continuous_projection (projection_inl ((GG) r)) ε t ρ).mpr hirr
  have hq₀ : IsKPQuasicuspidal ((GG) r) (D r) hn ρ₀.obj.representation :=
    (isKPQuasicuspidal_realPowerTwist_iff ((GG) r) (D r) hn t ρ.obj.representation).mpr hq
  have hred₀ := hasReducibleTensorInduction_shift H hn hA c hc ψ ε D h ρ s t hred
  have hred₀' := hasReducibleTensorInduction_shift H hn hA c hc ψ ε D h ρ
    (s * ((k : ℝ) + 1)) t hred'
  -- the unitarizable product inside the induction of the reordered comparison word
  obtain ⟨ωA, X', hX', P, hPnt, hPu, jP, hjP⟩ := exists_unitarizable_kpIntegerProduct_embedding
    hζ H hH hn hA c hc ψ hψ ε D h hk ρ₀ hirr₀ hq₀ χ₀ hχ₀ hnorm₀ hs hred₀ hred₀'
  let mτ := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hN B
  -- the socle of that induction
  have hϖ := residueNormalizedAbsoluteValue_uniformizerUnit_lt_one (F := F)
  obtain ⟨χ, V, hχ, hreg, hfin, hsoc, hprof⟩ := integerComparisonWordFamily_exists_socle hζ H hH
    hn hA c hc ψ hψ ε D h ρ₀ hirr₀ hq₀ hs hk hred₀ hred₀' (ϖ) hϖ mτ ωA X' hX'
  -- the socle lies in the unitarizable product, hence is unitarizable
  have hPfin := Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective jP hjP hfin
  let jV := IsIrreducibleSocle.finiteLengthSubobjectEmbedding hsoc hPfin (SmoothRep.hom jP) hjP
  have hVu : IsUnitarizable V.representation := hPu.of_injective jV.1 jV.2
  -- the socle is a genuine representation of the cover
  have hsoc' := hsoc
  obtain ⟨hVirr, jI, hjI, -⟩ := hsoc'
  let ι : V ⟶ _ := SmoothRep.ofHom jI
  obtain ⟨π', hπ'irr, hπ'adm, hπ'unit, ⟨hπ'V⟩⟩ := exists_genuine_of_injective_uniformInduction h
    ((GG) N) (D N) hn ε X' V hVirr ι hjI
  -- block scalars of the uniformizer
  let b := LocalField.residueNormalizedAbsoluteValue F (((ϖ : Fˣ)) ^ (n * r) : F) ^ s
  let zf : Fin (k + 2) → ℂ := fun i =>
    (kpLineTwistCentralCharacter H hn hA c hc ψ
      (s * reducibilityComparisonWord k ((k : ℝ) + 1) (reducibilityComparisonReorder k i)) χ₀
      ⟨coverScalarPower ((GG) r) n (ϖ), coverScalarPower_mem_center ((GG) r) n hA (ϖ)⟩ : ℂ)
  have hzf := fun i => comparisonWordFamily_coverScalarPower_centeredNorm H hn hA c hc ψ ε D ρ₀ s
    k ((k : ℝ) + 1) χ₀ hχ₀ hnorm₀ (reducibilityComparisonReorder k i)
  have hzn : ∀ i, ‖zf i‖ = reducibilityComparisonCenteredNorm k ((k : ℝ) + 1) b
      (reducibilityComparisonWord k ((k : ℝ) + 1) (reducibilityComparisonReorder k i)) :=
    fun i => (hzf i).2
  have hzτ : ∀ (i : Fin (k + 2)) (v : X'.obj),
      X'.obj.representation (coveredLeviBlockScalarPower B ((GG) N)
        (fun i => (KK) (B.size i)) H c mτ n i (ϖ)) v = zf i • v := fun i =>
    hX'.blockScalarPower_action B n ((GG) N) hn (D N) ε (fun i => (KK) (B.size i)) H c mτ hA
      (fun i => D (B.size i)) (by change 0 < k + 2; omega) i (ϖ) (zf i) (hzf i).1
  have hb0 : 0 < b := by
    apply Real.rpow_pos_of_pos
    apply AbsoluteValue.pos
    exact pow_ne_zero _ (Units.ne_zero _)
  have hb1 : b < 1 := by
    apply Real.rpow_lt_one (AbsoluteValue.nonneg _ _) _ hs
    rw [AbsoluteValue.map_pow]
    have hnr : n * r ≠ 0 := Nat.mul_ne_zero (NeZero.ne n) (by omega)
    exact pow_lt_one₀ (AbsoluteValue.nonneg _ _) hϖ hnr
  -- the labels of the first and last blocks
  have hlast : reducibilityComparisonWord k ((k : ℝ) + 1)
      (reducibilityComparisonReorder k (Fin.last (k + 1))) = 0 := by
    have hl : reducibilityComparisonReorder k (Fin.last (k + 1)) = Fin.last (k + 1) :=
      reducibilityComparisonReorder_apply_last k
    rw [hl, reducibilityComparisonWord_last]
  have hfirst : reducibilityComparisonWord k ((k : ℝ) + 1)
      (reducibilityComparisonReorder k 0) = k := by
    have h0 := reducibilityComparisonWord_reorder_of_lt ((k : ℝ) + 1) hk
    rw [Nat.cast_zero, sub_zero] at h0
    exact h0
  -- cuspidality of the transported tensor
  have hlamq : ∀ i, IsKPQuasicuspidal ((GG) r) (D r) hn
      (comparisonWordFamily H hn hA c hc ψ ε D ρ₀ s k ((k : ℝ) + 1)
        (reducibilityComparisonReorder k i)).obj.representation := fun i =>
    (isKPQuasicuspidal_realPowerTwist_iff ((GG) r) (D r) hn _ ρ₀.obj.representation).mpr hq₀
  have hAc := isKPStandardCuspidal_pullback_of_tensor' hn H c ε hA ((GG) N) (D N)
    (BlockShape.leviRootSubsetEquiv N B) B (kpRootShape_leviRootSubsetEquiv N B)
    (by change 0 < k + 2; omega) (fun i => (KK) (B.size i)) mτ (fun i => D (B.size i))
    (fun j => comparisonWordFamily H hn hA c hc ψ ε D ρ₀ s k ((k : ℝ) + 1)
      (reducibilityComparisonReorder k j)) hlamq ωA X' hX'
  -- non-unitarizability by the opposite Jacquet obstruction
  have hπ'nt : Nontrivial π'.obj := by
    let : π'.obj.representation.IsIrreducible := hπ'irr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ ((GG) N).Extension)
      π'.obj.representation.asModule
  let ι' := hπ'V.hom ≫ ι
  have hι' : Function.Injective (SmoothRep.hom ι') := by
    rw [SmoothRep.hom_comp]
    exact hjI.comp (SmoothRep.hom_hom_injective hπ'V)
  refine kp_not_isUnitarizable_of_uniformProfileNorms (hd := h) (σ := (GG) N)
    (κ := fun i => (KK) (B.size i)) (H := H) (c := c) (mB := mτ) (D := D N) (hn := hn) ε X' hAc
    hX'.1 zf hzτ χ hχ hreg π' ι' hι' hπ'adm (fun e q he hq' => ?_) (hπ'unit hVu)
  rw [(hprof e (he.of_iso h ((GG) N) (D N) hn hπ'V)).2,
    (hprof q (hq'.of_iso h ((GG) N) (D N) hn hπ'V)).1, hzn, hzn, hlast, hfirst]
  unfold reducibilityComparisonCenteredNorm
  rw [reducibilityComparisonMean_integer, ← Real.rpow_neg hb0.le]
  apply Real.rpow_lt_rpow_of_exponent_gt hb0 hb1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  linarith

end Integer

/-- **The integer case of the comparison of two positive reducibility points.** For an
irreducible quasicuspidal genuine representation `ρ` of a Kazhdan–Patterson cover and a positive
integer `k`, the numbers `s` and `s (k + 1)` are not both positive reducibility points of `ρ`. -/
theorem kpIntegerRatioIrreducibility : KPIntegerRatioIrreducibilityStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ D ε r h ρ hirr hq s k hk hpt hpt'
  exact false_of_integer_reducibility_ratio hζ H hH hn hA c hc ψ hψ ε D h ρ hirr hq hk hpt hpt'

end Langlands.KazhdanPatterson
