import Langlands.Representation.CuspidalInduction.Segments
import Langlands.Topology.Polyhedral.AffineEquiv
import Langlands.Topology.Polyhedral.Barycentric

/-! Finite polyhedral charts with all faces present. Overlap identifies
faces by affine equivalences, hence their affine dimensions agree. -/
noncomputable section
namespace CuspidalInduction
open Langlands.Topology.Polyhedral AffineMap
universe u v w a
variable {X : Type u} [PartialOrder X] {T : Type v}
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {cell : T → X} {line : T → T → ℝ → T}

structure OldPatch (cell : T → X) (line : T → T → ℝ → T)
    (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] where
  K : Langlands.Topology.Polyhedral.Complex E
  convex : Convex ℝ K.support
  f : E → T
  injective : Set.InjOn f K.support
  straight : ∀ x ∈ K.support, ∀ y ∈ K.support, ∀ r ∈ Set.Icc (0:ℝ) 1,
    f (lineMap x y r) = line (f x) (f y) r
  label : K.Face ↪o X
  lower : IsLowerSet (Set.range label)
  cells : ∀ C : K.Face, ∀ x ∈ C.region, cell (f x) = label C

namespace OldPatch
variable (M N : OldPatch cell line E)

def Agrees : Prop :=
  ∀ (C : M.K.Face) (D : N.K.Face), M.label C = N.label D →
    ∃ e : E ≃ᵃ[ℝ] E, e '' C.val = D.val ∧ ∀ x ∈ C.val, M.f x = N.f (e x)

end OldPatch

structure Patches (cell : T → X) (line : T → T → ℝ → T)
    (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] where
  pieces : Set (OldPatch cell line E)
  together : ∀ p q : X, ∃ M ∈ pieces, p ∈ Set.range M.label ∧ q ∈ Set.range M.label
  overlap : ∀ M ∈ pieces, ∀ N ∈ pieces, M.Agrees N

namespace Patches
variable (A : Patches cell line E)


include A in
theorem onto : Function.Surjective cell := by
  intro p
  obtain ⟨M,_,⟨C,rfl⟩,_⟩ := A.together p p
  obtain ⟨x,hx⟩ := C.region_nonempty
  exact ⟨M.f x,M.cells C x hx⟩

theorem dimension (M : OldPatch cell line E) (hM : M ∈ A.pieces) (C : M.K.Face) :
    ∀ N ∈ A.pieces, ∀ D : N.K.Face, N.label D = M.label C → D.dim = C.dim := by
  intro N hN D eq
  obtain ⟨e,he,_⟩ := A.overlap N hN M hM D C eq
  have h := (N.K.mapFace_dim e D).symm
  unfold Complex.Face.dim at h ⊢
  rw [Complex.mapFace_val,he] at h
  exact h

end Patches
end CuspidalInduction
