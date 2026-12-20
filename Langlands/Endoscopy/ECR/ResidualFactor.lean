import Langlands.Representation.Smooth.Factorization.TwoFactorExternalTensorProof
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Tensor.SmoothSubquotients

/-! # Extracting a simple residual factor from a product image -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open _root_.CategoryTheory SmoothRep MixedProductTensor TwoFactorExternalTensor
open scoped TensorProduct
universe u w v

variable {L : Type u} {H : Type w} [Group L] [Group H] [TopologicalSpace L]
  [TopologicalSpace H] {A : SmoothRep.{0,u,v} ℂ L} {B C : SmoothRep.{0,w,v} ℂ H}
  {X : SmoothRep.{0,max u w,v} ℂ (L × H)}

/-- A residual irreducible embeds on the right, and its product with the
fixed left representation is a simple subquotient of the source. -/
structure ResidualFactor (X : SmoothRep.{0,max u w,v} ℂ (L × H)) (A : SmoothRep.{0,u,v} ℂ L)
    (B C : SmoothRep.{0,w,v} ℂ H) : Prop where
  simple : C.IsIrreducible
  embedding : IsSubrepresentation C B
  product : (externalObj (A,C)).IsIrreducible
  occurs : IsSubquotient (externalObj (A,C)) X

namespace ResidualFactor

private theorem simple_slice (hA : A.IsIrreducible) (ha : A.IsAdmissible)
    (hB : B.HasFiniteLength) (N : Subrepresentation (externalObj (A,B)).representation)
    (hn : N ≠ ⊥) :
    ∃ S : Subrepresentation B.representation, IsAtom S ∧ ∀ (x : A) (y : B),
      y ∈ S → x ⊗ₜ[ℂ] y ∈ N := by
  let : A.representation.IsIrreducible := hA
  obtain ⟨a,b,ha0,hb0,hab⟩ := exists_pure_mem A.representation B.representation
    (fun f => (admissibleSchur_scalarEndomorphism _ ha hA f).exists) N hn
  let T := secondSlice A.representation B.representation N a
  have ht : T ≠ ⊥ := by
    have hb : b ∈ T := hab
    intro he
    rw [he] at hb
    exact hb0 (TwoFactorExistence.mem_bot_iff.mp hb)
  let : IsArtinian (MonoidAlgebra ℂ H) B.representation.asModule :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hB).2
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := B.representation)
  let : IsAtomic (Subrepresentation B.representation) := e.isAtomic_iff.mpr inferInstance
  obtain ⟨S,hs,hst⟩ := (eq_bot_or_exists_atom_le T).resolve_left ht
  refine ⟨S,hs,fun x y hy => ?_⟩
  have hmem : a ∈ firstSlice A.representation B.representation N y := hst hy
  have htop : firstSlice A.representation B.representation N y = ⊤ := by
    apply (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left
    intro he
    rw [he] at hmem
    exact ha0 (TwoFactorExistence.mem_bot_iff.mp hmem)
  change x ∈ firstSlice A.representation B.representation N y
  rw [htop]
  exact TwoFactorExistence.mem_top x

/-- An actual simple subobject of the image of a nonzero map to a product.
The source need not have finite length. -/
theorem of_map (hA : A.IsIrreducible) (ha : A.IsAdmissible) (hB : B.HasFiniteLength)
    (f : X.representation.IntertwiningMap (externalObj (A,B)).representation) (hf : f ≠ 0) :
    ∃ C, ResidualFactor X A B C ∧
      IsSubrepresentation (externalObj (A,C)) (subrepresentation (externalObj (A,B)) f.range) := by
  have hn : f.range ≠ ⊥ := by
    intro he
    apply hf
    ext x
    have hx : f x ∈ f.range := ⟨x,rfl⟩
    rw [he] at hx
    exact TwoFactorExistence.mem_bot_iff.mp hx
  obtain ⟨S,hs,hmem⟩ := simple_slice hA ha hB f.range hn
  let C := subrepresentation B S
  let : A.representation.IsIrreducible := hA
  let : C.representation.IsIrreducible :=
    FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom S hs
  let g := externalMap (Representation.IntertwiningMap.id A.representation) (hom (subtype B S))
  have hg : Function.Injective g := TensorProduct.map_injective_of_flat_flat _ _
    Function.injective_id (subtype_injective B S)
  have hle (t : A ⊗[ℂ] C) : g t ∈ f.range := by
    induction t with
    | tmul x y => exact hmem x y.val y.property
    | add t s ht hs => rw [map_add]; exact f.range.toSubmodule.add_mem ht hs
  let I := subrepresentation (externalObj (A,B)) f.range
  let i : (externalObj (A,C)).representation.IntertwiningMap I.representation :=
    { toLinearMap := g.toLinearMap.codRestrict f.range.toSubmodule hle
      isIntertwining' := fun p => LinearMap.ext fun t =>
        Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ g p t) }
  have hi : IsSubrepresentation (externalObj (A,C)) I :=
    ⟨ofHom i, fun _ _ h => hg (congrArg Subtype.val h)⟩
  let q : X.representation.IntertwiningMap I.representation :=
    { toLinearMap := f.toLinearMap.rangeRestrict
      isIntertwining' := fun p => LinearMap.ext fun t =>
        Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ f p t) }
  have hq : Function.Surjective q := by
    rintro ⟨_,t,ht⟩
    exact ⟨t,Subtype.ext ht⟩
  refine ⟨C,⟨inferInstanceAs C.representation.IsIrreducible,
    subrepresentation_isSubrepresentation S, ?_, ?_⟩,hi⟩
  · exact TwoFactorExternalTensor.irreducible A.representation C.representation
      (fun f => (admissibleSchur_scalarEndomorphism _ ha hA f).exists)
  · exact isSubquotient_iff_representation.mpr
      ((WeylBranchPieces.IsSubquotient.of_surjective q hq).trans
        (isSubquotient_iff_representation.mp hi.isSubquotient))

end ResidualFactor
end Langlands.Endoscopy.ECR
