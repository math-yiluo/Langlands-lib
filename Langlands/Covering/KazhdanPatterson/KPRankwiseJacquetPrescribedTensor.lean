import Langlands.Covering.KazhdanPatterson.KPRankwiseJacquetTensors
import Langlands.Covering.KazhdanPatterson.KPInducedProductWeakEquivalence
import Langlands.Covering.KazhdanPatterson.KPSegmentSingletonCommutation

/-! # Prescribed factors for a relative Jacquet tensor -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Geometric
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "𝓡" s:max => KPFamilyRep K H c ε D s

variable {r : ℕ} (B : BlockShape r) (S : BlockRefinement B)

/-- Read a family of refined block factors in the flattened coordinates. -/
def flattenedRankRep (β : ∀ i j, 𝓡 ((S i).size j))
    (k : Fin (B.flatten S).length) : 𝓡 ((B.flatten S).size k) :=
  β (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2

private theorem flattenedRankRep_flattenBlockEquiv_heq (β : ∀ i j, 𝓡 ((S i).size j))
    (i : Fin B.length) (j : Fin (S i).length) :
    HEq (flattenedRankRep K H c D ε B S β (B.flattenBlockEquiv S ⟨i, j⟩)) (β i j) := by
  have h (k : Σ i : Fin B.length, Fin (S i).length) (hk : k = ⟨i, j⟩) :
      HEq (β k.1 k.2) (β i j) := by
    subst k
    rfl
  exact h _ ((B.flattenBlockEquiv S).symm_apply_apply ⟨i, j⟩)

/-- Reading a flattened family back in its refined block coordinates recovers
its individual factors. -/
theorem nestedRankRep_flattenedRankRep (β : ∀ i j, 𝓡 ((S i).size j)) (i) (j) :
    nestedRankRep B S K H c ε D (flattenedRankRep K H c D ε B S β) i j = β i j := by
  apply eq_of_heq
  exact (nestedRankRep_heq B S K H c ε D (flattenedRankRep K H c D ε B S β) i j).trans
    (flattenedRankRep_flattenBlockEquiv_heq K H c D ε B S β i j)

/-- The irreducibility of the refined block factors gives irreducibility in
flattened coordinates. -/
theorem flattenedRankRep_isIrreducible (β : ∀ i j, 𝓡 ((S i).size j))
    (hβ : ∀ i j, letI := (D ((S i).size j)).topology; (β i j).obj.IsIrreducible)
    (k : Fin (B.flatten S).length) :
    letI := (D ((B.flatten S).size k)).topology
    (flattenedRankRep K H c D ε B S β k).obj.IsIrreducible :=
  hβ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2

set_option maxHeartbeats 1500000 in
/-- If the rankwise Jacquet length formula holds and the given block Jacquet
modules are genuine tensors, the relative Jacquet module has a genuine tensor
presentation with the prescribed irreducible factors. -/
theorem exists_genuineTensor_refinedJacquet_flattenedRankRep
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (m : KPShapeComparison (K := K) (H := H) (c := c) B)
    (mᵢ : ∀ i, KPShapeComparison (K := K) (H := H) (c := c) (S i))
    (m₀ : KPShapeComparison (K := K) (H := H) (c := c) (B.flatten S))
    (hB : 0 < B.length) (hS : ∀ i, 0 < (S i).length) (hC : 0 < (B.flatten S).length)
    (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
    (hm₀ : ∀ g, m₀.cochain g = 1)
    (π : ∀ i : Fin B.length, 𝓡 (B.size i)) (β : ∀ i j, 𝓡 ((S i).size j))
    (hβ : ∀ i j, letI := (D ((S i).size j)).topology; (β i j).obj.IsIrreducible)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B)
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (hτ : IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε
      (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ)
    (hblock : HasKPRankwiseJacquetTensors hn K H c D ε hA B S mᵢ hS π β)
    (hlen : (letI := (D r).topology;
      repLength ((refinedCoveredFineJacquetFunctor B S (𝒢 r) (D r) hn).obj τ.obj).representation) =
        ∏ i : Fin B.length, (letI := (D (B.size i)).topology;
          repLength ((kpNormalizedJacquet (𝒢 (B.size i)) (D (B.size i)) hn ε (S i)).obj
            (π i)).obj.representation)) :
    ∃ (X : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (B.flatten S))
      (ω₀ : Subgroup.center (𝒢 r).Extension →* ℂˣ),
      (letI := (D r).topology;
        Nonempty ((refinedCoveredFineJacquetFunctor B S (𝒢 r) (D r) hn).obj τ.obj ≅ X.obj)) ∧
      IsGenuineMetaplecticTensorProduct (B.flatten S) n (𝒢 r) hn (D r) ε
        (fun i => K ((B.flatten S).size i)) H c m₀ hA (fun i => D ((B.flatten S).size i)) hC
        (flattenedRankRep K H c D ε B S β) ω₀ X := by
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  have hlen₁ : repLength ((refinedCoveredFineJacquetFunctor B S (𝒢 r) (D r) hn).obj τ.obj).representation = 1 := by
    rw [hlen]
    apply Finset.prod_eq_one
    intro i _
    obtain ⟨_, hi⟩ := hblock i
    exact repLength_eq_one_iff.mpr hi.1
  obtain ⟨X, α, hα, ω₀, eX, hX, hclass⟩ := exists_genuineTensor_refinedJacquet_of_rankwise
    hn K H c D ε hA B S mᵢ hS π β hfac m m₀ hB hC hm hmᵢ hm₀ τ ω hτ hβ hblock hlen₁
  let β₀ := flattenedRankRep K H c D ε B S β
  have hβ₀ := flattenedRankRep_isIrreducible K H c D ε B S β hβ
  have hweak : KPBlockwiseWeaklyEquivalent hn K H c D ε (B.flatten S) α β₀ := by
    intro k
    refine (kpWeakClassOf_eq_iff (hα k) (hβ₀ k)).mp ?_
    obtain ⟨⟨i, j⟩, rfl⟩ := (B.flattenBlockEquiv S).surjective k
    exact (hclass i j).trans (kpWeakClassOf_eq_of_heq hn K H c D ε
      (B.flatten_size_flattenBlockEquiv S ⟨i, j⟩).symm
      (flattenedRankRep_flattenBlockEquiv_heq K H c D ε B S β i j).symm (hβ i j) (hβ₀ _))
  exact ⟨X, ω₀, eX, IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences
    (B.flatten S) n (𝒢 r) hn (D r) ε (fun i => K ((B.flatten S).size i)) H c m₀ hA
    (fun i => D ((B.flatten S).size i)) hC hweak hX⟩

end Langlands.KazhdanPatterson
