import Langlands.Stabilization.Geometric.Descent.JordanFactor
import Langlands.GroupScheme.SubgroupPreimageQuotient

/-! # Embedding the global kernel in the descendant -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.GlobalDescendant

open GroupScheme SubgroupPreimage Global

variable {F : Type u} [Field F] [NumberField F] {G Q H : GlobalKGroup F}
    {q : GlobalCentralExtension G Q} {i : G.Index} {l : H.Index}
    {s : (G.component i).points} (E : GlobalDescendant q s H l)

private theorem quotient_globalKernel (q : GlobalCentralExtension G Q) (i : G.Index) :
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (q.globalKernel.embed i)) (q.map i) := by
  have h := q.quotient i
  rw [← q.kernel_eq] at h
  exact h

/-- The original torus in the component identified with the inverse image of
    the neutral centralizer. -/
def centerEmbedding : q.globalKernel.Z.toGrp ⟶ (H.component l).G := by
  let := (q.globalKernel.closed i).mono_overHom
  exact quotientKernelInclusion (q.map i) (neutralι (Q.component (q.index i)).reductive
    (rationalPoints.map (q.map i) s)) (q.globalKernel.embed i) (quotient_globalKernel q i) ≫
      E.iso.inv

@[reassoc]
theorem centerEmbedding_comp : E.centerEmbedding ≫ E.inclusion = q.globalKernel.embed i := by
  let := (q.globalKernel.closed i).mono_overHom
  unfold centerEmbedding inclusion descendantι
  rw [Category.assoc, Iso.inv_hom_id_assoc, quotientKernelInclusion_comp]

theorem centerEmbedding_closed : IsClosedSubgroup E.centerEmbedding :=
  IsClosedSubgroup.of_comp E.inclusion_closed (by
    rw [E.centerEmbedding_comp]
    exact q.globalKernel.closed i)

theorem centerEmbedding_central : IsCentral E.centerEmbedding := by
  apply IsCentral.of_comp E.inclusion_closed.mono_overHom (j := E.inclusion)
  rw [E.centerEmbedding_comp]
  exact q.globalKernel.central i

end Langlands.Stabilization.Geometric.Descent.GlobalDescendant
