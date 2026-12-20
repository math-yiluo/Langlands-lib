import Langlands.Endoscopy.CoTempered.OneBlock

/-! # The one-block coordinate identities

A transported operator `ParabolicModel.Operator.reindex` agrees with the original
operator after postcomposition by the change of coordinates, separately on the
normalized map, on the paired extension and on the self-map. The one-block
statement is the specialization to the evaluation of the GL tensor. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.ParabolicModel

universe g r s

variable {G M N : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]
    {P : ParabolicModel G M} (e : M ≃ₜ* N)
    {V : Type r} [AddCommGroup V] [Module ℂ V] {U : Type s} [AddCommGroup U] [Module ℂ U]
    {π : Representation ℂ M V} (σ : Representation ℂ N U)
    (T : π.Equiv (σ.comp e.toMonoidHom))

/-- `indReindex` postcomposes the values of a section by `T`. -/
theorem indReindex_apply
    (f : Induction.SmoothFunctions P.P (Langlands.twist P.half.toMonoidHom (π.comp P.project)))
    (g : G) : (indReindex e σ T P f).1.1 g = T (f.1.1 g) := rfl

/-- The transported normalized map is the original one followed by `T` on values. -/
theorem Operator.reindex_normalized_apply {w : P.Lift} (A : Operator π w)
    (f : Induction.SmoothFunctions P.P (Langlands.twist P.half.toMonoidHom (π.comp P.project)))
    (g : G) :
    ((A.reindex e σ T).normalized (indReindex e σ T P f)).1.1 g =
      T ((A.normalized f).1.1 g) := by
  change T ((A.normalized ((indReindex e σ T P).symm (indReindex e σ T P f))).1.1 g) = _
  rw [Representation.Equiv.symm_apply_apply]

/-- The transported extension is the original one conjugated by `T`. -/
theorem Operator.reindex_extension_apply {w : P.Lift} (A : Operator π w) (v : V) :
    (A.reindex e σ T).extension (T v) = T (A.extension v) := by
  change T (A.extension (T.symm (T v))) = T (A.extension v)
  rw [Representation.Equiv.symm_apply_apply]

/-- The transported self-map is the original self-map conjugated by `indReindex`. -/
theorem Operator.reindex_selfMap_apply {w : P.Lift} (A : Operator π w)
    (f : Induction.SmoothFunctions P.P (Langlands.twist P.half.toMonoidHom (π.comp P.project))) :
    (A.reindex e σ T).selfMap (indReindex e σ T P f) = indReindex e σ T P (A.selfMap f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change (A.reindex e σ T).extension
      (((A.reindex e σ T).normalized (indReindex e σ T P f)).1.1 g) =
    T (A.extension ((A.normalized f).1.1 g))
  rw [Operator.reindex_normalized_apply, Operator.reindex_extension_apply]

end Langlands.Endoscopy.Classification.ParabolicModel

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification

universe u v w i g r o a

/-- On a one-block presentation, evaluation of the GL tensor identifies the
transported normalized map, extension and self-map with the original ones. -/
theorem oneBlock : OneBlockStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R x p h j z c A F T
  exact ⟨fun f g => ParabolicModel.Operator.reindex_normalized_apply _ _ _ (R.op p z c) f g,
    fun v => ParabolicModel.Operator.reindex_extension_apply _ _ _ (R.op p z c) v,
    fun f => ParabolicModel.Operator.reindex_selfMap_apply _ _ _ (R.op p z c) f⟩

end Langlands.Endoscopy.CoTempered
