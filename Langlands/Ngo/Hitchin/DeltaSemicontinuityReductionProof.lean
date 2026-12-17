import Langlands.Ngo.Hitchin.DeltaSemicontinuityReduction
import Langlands.Ngo.DeltaStrataProof

/-!
# Proof that 5.6.2 and 5.6.5 follow from Lemmas 5.6.1 and 5.6.3

Ngô, *Le lemme fondamental pour les algèbres de Lie*, 5.6.2 and 5.6.5 (printed pp. 100–101).
The upper level sets of `δ` are complements of loci where the abelian rank is large, so they are
closed by Lemme 5.6.3; the factorization through the strata comes from Lemme 5.6.1, and the
frontier condition turns closedness into the decrease along the strata.
-/

universe u v w z

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme Langlands.AbelianScheme
open Langlands.AlgebraicGeometry.SchemeFiberGeometry (componentCountGeometricPoint)
open Langlands.Topology (FrontierStratification)

namespace Langlands.Ngo.Hitchin.DeltaSemicontinuityReductionProof

/-- A natural-number function whose upper level sets are closed and which factors through the
labels of a frontier stratification factors through an antitone function of the labels. -/
theorem antitone_of_isClosed_le {Y : Type*} [TopologicalSpace Y] (S : FrontierStratification Y)
    (δ : Y → ℕ) (hδ : ∀ m : ℕ, IsClosed {y | m ≤ δ y}) (δS : S.Index → ℕ)
    (h : ∀ y, δ y = δS (S.label y)) : Antitone δS := by
  intro i j hij
  obtain ⟨y, hy⟩ := (S.irreducible i).nonempty
  have hy' : y ∈ closure {x | S.label x = j} := by
    rw [S.frontier j]
    exact (show S.label y ≤ j from hy.symm ▸ hij)
  have hsub : closure {x | S.label x = j} ⊆ {x | δS j ≤ δ x} :=
    (hδ (δS j)).closure_subset_iff.mpr fun x hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [h x, hx]
  have := hsub hy'
  simp only [Set.mem_ofPred_eq] at this hy
  rw [h y, hy] at this
  exact this

/-- If at every geometric point the abelian rank of a smooth commutative group scheme plus a
natural-number function of the image point is `n`, the upper level sets of the function are the
complements of loci where the abelian rank is large, hence closed by lower semicontinuity of the
abelian rank. -/
theorem isClosed_le_of_rank_add {S : Scheme.{u}} (E : CommGroupScheme S) (hE : Smooth E.X.hom)
    (hrank : ChevalleyRankSemicontinuityStatement.{u}) (δ : S → ℕ) (n : ℕ)
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S) (r t : ℕ),
      HasChevalleyRanks ((CommGroupScheme.baseChange s).obj E) r t →
        r + δ (s (IsLocalRing.closedPoint Ω)) = n) (m : ℕ) :
    IsClosed {y | m ≤ δ y} := by
  have hset : {y | m ≤ δ y} = (chevalleyRankLocus E fun a _ => n + 1 - m ≤ a)ᶜ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, chevalleyRankLocus]
    constructor
    · rintro hy ⟨Ω, _, _, s, a, t, ⟨p, hp⟩, hst, ha⟩
      have hp' : s (IsLocalRing.closedPoint Ω) = y := by
        rw [← hp, Subsingleton.elim p (IsLocalRing.closedPoint Ω)]
      have := h Ω s a t hst
      rw [hp'] at this
      omega
    · intro hy
      by_contra hlt
      apply hy
      obtain ⟨a, t, hat⟩ := (hrank S E hE).1 (AlgebraicClosure (S.residueField y))
        (componentCountGeometricPoint y)
      have := h _ _ a t hat
      rw [componentCountGeometricPoint_closedPoint y] at this
      exact ⟨AlgebraicClosure (S.residueField y), inferInstance, inferInstance,
        componentCountGeometricPoint y, a, t,
        ⟨IsLocalRing.closedPoint _, componentCountGeometricPoint_closedPoint y⟩, hat,
        by omega⟩
  rw [hset, isClosed_compl_iff]
  exact (hrank S E hE).2.2.1 _

/-- Closed upper level sets give locally closed level sets. -/
theorem isLocallyClosed_eq_of_isClosed_le {Y : Type*} [TopologicalSpace Y] (δ : Y → ℕ)
    (hδ : ∀ m : ℕ, IsClosed {y | m ≤ δ y}) (m : ℕ) : IsLocallyClosed {y | δ y = m} := by
  have : {y | δ y = m} = {y | m ≤ δ y} ∩ {y | m + 1 ≤ δ y}ᶜ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
    omega
  rw [this]
  exact (hδ m).isLocallyClosed.inter (hδ (m + 1)).isOpen_compl.isLocallyClosed

end Langlands.Ngo.Hitchin.DeltaSemicontinuityReductionProof

namespace Langlands.Ngo.Hitchin

open DeltaSemicontinuityReductionProof

/-- Ngô 5.6.2 and 5.6.5 follow from Lemme 5.6.3 and Lemme 5.6.1. -/
theorem deltaAntitoneOnStrataReduction : DeltaAntitoneOnStrataReduction.{u, v, w, z} := by
  intro hrank hconst k _ X _ _ hX A _ _ T C π _ _ _ rs _ Wₛ _ _ ρ hπ a x W _ _ D _ _ φ P _ _ F L _ _ _ κ hk
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hc := hconst k X hX A T C π rs Wₛ ρ hπ a x W D φ P F L κ hk
  intro U Δ δ E n hE hEn
  obtain ⟨hD, hS⟩ := hc
  have hδ : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (s : Spec (CommRingCat.of Ω) ⟶ (pointedBase X rs a π x).left) (r t : ℕ),
      HasChevalleyRanks ((CommGroupScheme.baseChange s).obj E) r t →
        r + δ (s (IsLocalRing.closedPoint Ω)) = n := by
    intro Ω _ _ s r t hrt
    have := hEn Ω s r t hrt
    rw [← deltaAtPoint_closedPoint Δ hD Ω (s ≫ forgetToRegular X rs a π x)] at this
    exact this
  have hclosed : ∀ m : ℕ, IsClosed {y | m ≤ δ y} :=
    isClosed_le_of_rank_add E hE hrank δ n hδ
  refine ⟨fun m => ⟨hclosed m, isLocallyClosed_eq_of_isClosed_le δ hclosed m⟩, ?_⟩
  intro N p M hM S
  choose δS hδS using hS N p M hM S
  have hfac : ∀ y, δ y = δS (S.strata.label y) := fun y => hδS _ y rfl
  exact ⟨δS, antitone_of_isClosed_le S.strata δ hclosed δS hfac, hfac⟩

end Langlands.Ngo.Hitchin
