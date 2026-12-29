import Langlands.Stabilization.Geometric.OrdinaryLevels
import Langlands.Stabilization.Geometric.OrdinaryRecursionProof
import Langlands.Stabilization.Geometric.InvariantGenerationProof
import Langlands.Stabilization.Geometric.OrbitalSupportProof

/-! # The invariant expansion throughout the ordinary recursion -/

noncomputable section

open Langlands.Global Filter
open scoped Classical

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type} [Field F] [NumberField F]

/-- A discrete family of basis indices is finite in each part. -/
theorem discreteIndices_part (B : CoefficientCase.{0,0,0,0} F)
    {J : B.ζ.Part B.V → Type} (b : ∀ p, Module.Basis (J p) ℂ (B.D.U p))
    (E : Set (Σ p, J p)) (he : B.T.DiscreteIndices E) (p : B.ζ.Part B.V) :
    {j | (⟨p, j⟩ : Σ q, J q) ∈ E}.Finite := by
  by_cases h : Nonempty (J p)
  · obtain ⟨j⟩ := h
    obtain ⟨f, hf⟩ : ∃ f : B.T.space, ¬ Disjoint (B.T.support f) (B.ζ.locus B.V p) := by
      by_contra! hn
      apply (b p).ne_zero j
      exact Subtype.ext (LinearMap.ext fun f => (localization B.D).1 p _ f (hn f))
    have hs := he (B.T.support f) ⟨{f}, by simp⟩
    exact (hs.preimage_embedding (Function.Embedding.sigmaMk p)).subset fun _ hj => ⟨hj, hf⟩
  · exact Set.finite_empty.subset fun j _ => (h ⟨j⟩).elim

namespace OrdinaryFamily

variable {A : OrdinaryFamily F}

private theorem inhabited_unique (h : A.Inputs) : Nonempty A.Solution ∧ Subsingleton A.Solution := by
  obtain ⟨ha, hc⟩ := ordinaryRecursion A h
  constructor
  · obtain ⟨a, he⟩ := ha.exists
    obtain ⟨b, hb⟩ := (hc a he).2.2.2.1.exists
    exact ⟨a, he, b, hb⟩
  · constructor
    rintro ⟨a, he, b, hb⟩ ⟨a', he', b', hb'⟩
    obtain rfl := ha.unique he he'
    obtain rfl := (hc a he).2.2.2.1.unique hb hb'
    rfl

namespace Solution

variable [DecidableEq (Place F)] {U : A.Solution}

private theorem Enlarged.ellipticInputs {B : CoefficientCase.{0,0,0,0} F}
    {S : Finset (Place F)} {Y : B.Enlargement S} (h : U.Enlarged Y)
    (hc : A.Conclusions U.a) : Y.EllipticInputs := by
  obtain ⟨⟨i, hi, _⟩, hp⟩ := h
  have he : (U.problem i).C.EllipticInputs := ((hc.2.2.2.2 U.b U.solves).1 i).1
  rw [hi] at he
  exact ⟨he, hp⟩

namespace Levels

variable (D : U.Levels)

private theorem support (hc : A.Conclusions U.a) : D.EllipticSupport := by
  intro i
  filter_upwards [D.enlarged i] with S hs h
  exact ⟨(hs h).1.ellipticInputs hc, fun j => ((hs h).2 j).ellipticInputs hc⟩

private theorem rank (i : ↥A.settings) (j : (D.L i).Index) :
    ∃ m, U.problem m = ((D.L i).levi j).M ∧
      (U.problem m).G.inductionRank < (U.problem i).G.inductionRank := by
  obtain ⟨m, hm⟩ := D.member i j
  refine ⟨m, hm, ?_⟩
  rw [hm]
  have hp := ((D.L i).levi j).proper ((D.L i).levi j).M.G.nonempty.some
    (U.problem i).G.nonempty.some
  unfold GlobalKGroup.inductionRank
  split_ifs <;> omega

private theorem generation (hs : D.EllipticSupport) (i : ↥A.settings) :
    let B := U.problem i
    (∀ γ, B.C.a γ ≠ 0 → γ ∈ (D.L i).Γ) ∧ (D.L i).InvariantGenerated ∧
    ∀ p, ∀ᶠ S in atTop, ∀ h : B.V ⊆ S,
      B.C.invariantBlocks orbital p = (D.X i S h).block (D.W i) p := by
  have hf (p : i.val.ζ.Part i.val.V) : {j | (⟨p, j⟩ : i.val.D.Γ) ∈ (D.L i).Γ}.Finite :=
    (discreteIndices_part (U.problem i) i.val.D.A (D.L i).ΓE (D.discrete i) p).subset
      fun _ hj => (orbitalSupport (D.L i)).2.1 hj
  exact (invariantGeneration (D.L i) (D.W i) (D.restriction i)).2 (D.X i) hf (hs i) (D.expansion i)

private theorem conclusions (H : A.Inputs) (hc : A.Conclusions U.a) : D.Conclusions := by
  have hs := D.support hc
  have hi := fun i => (D.generation hs i).2.1
  have hg := orbitalGeneration (A.system U.a) U.b D.L U.solves hi D.restriction D.induction
  have hcrit := (hc.2.2.2.2 U.b U.solves).2.2 D.L hi D.restriction D.induction
  refine ⟨hs, ?_⟩
  intro i
  obtain ⟨ha, hgen, hparts⟩ := D.generation hs i
  obtain ⟨_, N, M, hsep, ho⟩ := H.normalized i
  have hv := (testMultipliers F _ _ _ _ _ i.val.D N M hsep ho).1
  exact ⟨D.rank i, hv, ha, hparts, hgen, (hg i).1, (hg i).2.1, hcrit i⟩

end Levels
end Solution
end OrdinaryFamily

theorem ordinaryLevels : OrdinaryLevelsStatement := by
  intro F _ _ _ A H
  obtain ⟨hne, hu⟩ := OrdinaryFamily.inhabited_unique H
  refine ⟨hne, hu, ?_⟩
  intro U
  have hc := (ordinaryRecursion A H).2 U.a U.extracts
  exact ⟨hc, fun D => D.conclusions H hc⟩

end Langlands.Stabilization.Geometric
