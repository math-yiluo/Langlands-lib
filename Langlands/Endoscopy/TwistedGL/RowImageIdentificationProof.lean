import Langlands.Endoscopy.TwistedGL.RowImageIdentificationStatement
import Langlands.Endoscopy.TwistedGL.LanglandsProjectionProof

/-! # Identifying specified row quotients with the images of normalized reversals -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric NormalizedIntertwining Classification

universe u v

/-- Two surjections to irreducible quotients of a representation with irreducible
head specify a unique equivalence intertwining the quotient maps. -/
private theorem uniqueHeadComparison {G : Type u} [Group G] {X J L : Type v}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup J] [Module ℂ J]
    [AddCommGroup L] [Module ℂ L] {ρ : Representation ℂ G X}
    {π : Representation ℂ G J} {τ : Representation ℂ G L}
    (h : IsIrreducibleHead ρ τ) (hπ : Representation.IsIrreducible π)
    (q : ρ.IntertwiningMap π) (p : ρ.IntertwiningMap τ)
    (hq : Function.Surjective q) (hp : Function.Surjective p) :
    ∃! e : π.Equiv τ, ∀ x, e (q x) = p x := by
  let a := headEquivOfSurjective q hq (h.headKernel_eq π hπ q hq)
  let b := headEquivOfSurjective p hp (h.headKernel_eq τ h.1 p hp)
  have hab : ∀ x, (a.symm.trans b) (q x) = p x :=
    fun x => congrArg b (a.symm_apply_apply (toHead ρ x))
  refine ⟨a.symm.trans b, hab, ?_⟩
  intro e he
  apply Representation.Equiv.ext
  funext y
  obtain ⟨x, rfl⟩ := hq y
  exact (he x).trans (hab x).symm

/-- The comparison fixed by the row surjections also identifies their induced
maps on all sections, for every complex outer parameter. -/
theorem rowImageIdentification : RowImageIdentificationStatement.{u,v} := by
  intro p _ F ψ ν n hn B S δ v Q J q
  let := F.canonicalTopologicalData.topology
  intro hδ hv hJ hQ hq
  let T := F.canonicalTopologicalData
  let Y := refinedBlocks T B S δ v
  let L := rowImages.{u,v} F B S δ v Q
  let r := imageRowMaps.{u,v} F B S δ v Q
  constructor
  · have h := (langlandsProjectionOrderedRows.{u,v} F ψ ν hn B S δ v J hδ hv hJ Q hQ).1
    have hi := fun i => uniqueHeadComparison (h i).1 (hJ i).1.1 (q i) (r i) (hq i)
      (localImageQuot_surjective T B S δ (rowReversals B S) v Q i)
    choose b hb using fun i => (hi i).exists
    refine ⟨b, hb, ?_⟩
    intro c hc
    funext i
    exact (hi i).unique (hc i) (hb i)
  · intro b hb t f
    let e := refinementSourceEquiv T B S Y δ v t (fun _ => Iso.refl _)
    have hcomp : (fun i => (b i).toIntertwiningMap.comp (q i)) = r := by
      funext i
      apply Representation.IntertwiningMap.ext
      exact LinearMap.ext (hb i)
    have h := inducedBlockMap_comp T (B := B) (π₁ := Y) (π₂ := J) (π₃ := L)
      q (fun i => (b i).toIntertwiningMap) t (e.symm f)
    rw [hcomp] at h
    exact h.symm

end Langlands.Endoscopy.TwistedGL
