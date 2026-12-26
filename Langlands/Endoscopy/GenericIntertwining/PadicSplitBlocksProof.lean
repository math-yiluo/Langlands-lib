import Langlands.Endoscopy.GenericIntertwining.PadicSplitBlocks
import Langlands.Endoscopy.GenericIntertwining.ClassicalCorootLabelsProof
import Langlands.Endoscopy.GenericIntertwining.PadicBlockDualityProof
import Langlands.Endoscopy.GenericIntertwining.PadicBlockWeightsProof

/-! # Returning fibres for a split diagram -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned ClassicalFold ArthurNormalization LiftScalar
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open scoped Classical

universe u v

namespace ArtinBlocks

variable {G : Type u} [Group G] [TopologicalSpace G]

private def trivialOn (V : FiniteRepresentation.{0,u,v} ℂ G) : FiniteRepresentation.{0,u,v} ℂ G :=
  FiniteRepresentation.of (Representation.trivial ℂ G V)

private lemma trivial_cont (V : FiniteRepresentation.{0,u,v} ℂ G) : (trivialOn V).IsContinuous := by
  let := moduleTopology ℂ (Module.End ℂ (trivialOn V))
  exact continuous_const (y := (1 : Module.End ℂ (trivialOn V)))

private lemma trivial_data {k : Kind} {n : ℕ} {L : Levi k n} (hk : k ≠ .linear)
    (hs : ∀ α, L.galois.act α = α) (β : Weight n) (V : FiniteRepresentation.{0,u,v} ℂ G)
    (w : G) (τ : Lattice n →+ Additive ℂˣ) (hw : HasWeights (V.representation w) τ (lines L β)) :
    RootBasis L (1 : G →ₜ* ℂˣ) β (trivialOn V) ∧
    LeviPart (V.representation w) ((trivialOn V).representation w) τ (lines L β) := by
  constructor
  · obtain ⟨f, B, _, _⟩ := hw
    have hno : ¬ OddUnitary L := fun h => hk h.1
    refine ⟨id, B.reindex f, fun _ => 1, fun j => (hs j.val).symm, fun _ => one_mul _,
      fun _ _ => (ite_eq_right hno).symm, ?_⟩
    intro g j
    rw [ite_eq_left (show (1 : G →ₜ* ℂˣ) g = 1 from rfl)]
    rfl
  · refine ⟨LinearEquiv.refl ℂ V, V.representation w, ?_, hw⟩
    exact (mul_one (V.representation w)).symm

end ArtinBlocks

open ArtinBlocks

theorem padicSplitBlocks : PadicSplitBlocksStatement.{u,v} := by
  intro p _ F e ψ w hw k n L hk hL hs P hP X pair hpair hc ho τ ht
  have hret (β : Weight n) (hβ : β ∈ P.returning) : β ∈ positiveWeights L := by
    rw [← hP]
    exact (Finset.mem_filter.mp hβ).2.1
  have hdata (β : Weight n) (hβ : β ∈ P.returning) :
      Nonempty (WeilDeligneRepresentation.Equiv (pair β).dual (pair (-β))) ∧
      HasWeights ((pair β).representation w) τ (lines L β) := by
    obtain ⟨hn, hr, χ, hχ, χ', hχ', rfl, ⟨i, hi, hi'⟩, hd, hq⟩ :=
      classicalCorootLabels L hk hL β (hret β hβ)
    constructor
    · apply (padicBlockDuality F).2.2 L X pair hpair χ hχ χ' hχ' hn hr
      intro he
      rw [he, hi']
      exact ho i hi
    · exact padicBlockWeights F e w hw L X pair hpair χ hχ χ' hχ' hn hr τ
        (standardLines L χ) (standardLines L χ') (ht χ hχ)
        (fun h => ⟨ht χ' hχ', hd h⟩) hq
  let J : PadicClassical.Parameter.{u,v} ψ w L P := {
    splitting := .split
    split := fun _ => hs
    pair := pair
    cont := hc
    opposite := fun β hβ => (hdata β hβ).1
    torus := τ
    pinned := fun β => trivialOn (pair β).toFiniteRepresentation
    continuous := fun β => trivial_cont (pair β).toFiniteRepresentation
    basis := fun β hβ =>
      (trivial_data hk hs β (pair β).toFiniteRepresentation w τ (hdata β hβ).2).1
    levi := fun β hβ =>
      (trivial_data hk hs β (pair β).toFiniteRepresentation w τ (hdata β hβ).2).2 }
  exact ⟨J, rfl, rfl, rfl⟩

end Langlands.Endoscopy.GenericIntertwining
