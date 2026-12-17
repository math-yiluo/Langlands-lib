import Langlands.Ngo.Counting.LatticeTransfer
import Langlands.Ngo.Counting.LatticeGroupProof
import Langlands.Ngo.Counting.LatticeRefinementProof
import Langlands.Ngo.Counting.LatticeTransitionProof
import Langlands.Ngo.Counting.EtaleTransferProof

/-! # Inverse pullback on character spaces along a lattice refinement -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

universe u

/-- Characters agreeing on the original group have canonically identified
compactly supported cohomology along a finite-index lattice refinement. -/
theorem latticeTransfer : LatticeTransferStatement.{u} := by
  intro ℓ _ k _ _ _ _ G Q' Q _ _ _ L' L hle hidx q' q hq' hq
    X Y' Y _ _ _ _ _ _ _ a b' b π' π ha hπ' hπ hb' hb
  obtain ⟨unique, props⟩ :=
    (latticeRefinement k G L' L hle hidx X Y a π ha hπ).2 Y' π' hπ'
  refine ⟨unique, ?_⟩
  intro r hr
  have hfin := (props r hr).1
  obtain ⟨⟨f, hf, -⟩, transition⟩ := latticeTransition k G Q' Q L' L hle hidx q' q hq' hq
  obtain ⟨hfinf, hetf, hsurjf, -, act⟩ := transition f hf
  obtain ⟨heq, ht⟩ := act X Y' Y a b' b π' π r ha hπ' hπ hb' hb hr
  have transfer := etaleTransfer ℓ k Q' Q f Y' Y b' b r heq ht
  refine ⟨hfin, ?_⟩
  intro χ' χ hχ
  have hcomp : χ' = χ.comp (geometricHom k Q' Q f) := by
    apply MonoidHom.ext
    intro p
    obtain ⟨g, rfl⟩ := (latticeGroup k G L' Q' q' hq').2.2.1 p
    rw [hχ, MonoidHom.comp_apply]
    apply congrArg χ
    change g ≫ q.hom.hom = (g ≫ q'.hom.hom) ≫ f.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hf]
  subst χ'
  obtain ⟨e, he⟩ := transfer.2 χ
  refine ⟨e, he, ?_⟩
  intro e' he'
  funext i
  apply LinearEquiv.ext
  intro v
  apply Subtype.ext
  apply (transfer.1 i).1
  exact (he'.1 i v).trans (he.1 i v).symm

end Langlands.Ngo.Counting
