import Langlands.Ngo.Hitchin.PicardDiscReductionOfFiniteTypeProof
import Langlands.Ngo.Hitchin.PicardDiscProduct

/-! # The stack kernel as the product of the local kernels: proof -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- The product description follows from its refinement with the local
reductions: choose the discs and presentations supplied by `IsPicardDiscKernel`
and forget the identification of the factors. -/
theorem picardDiscProduct_of (h : PicardDiscReductionOfFiniteTypeStatement.{u}) :
    PicardDiscProductStatement.{u} := by
  intro k _ X _ _ Ω _ _ t J H j hJa hHa hJs hHs V hV S hS Q hQ
  choose d hd hk using hQ
  have hJda := fun x => (hk x).1
  have hHda := fun x => (hk x).2.1
  have hJds := fun x => (hk x).2.2.1
  have hHds := fun x => (hk x).2.2.2.1
  have hQa : ∀ x, IsAffineHom (Q x).X.hom := fun x => (hk x).2.2.2.2.2.1
  have hQf : ∀ x, LocallyOfFiniteType (Q x).X.hom := fun x => by
    have := (hk x).2.2.2.2.2.2.1
    infer_instance
  obtain ⟨R, e, _⟩ := h k X Ω t j hJa hHa hJs hHs V hV S hS Q d hQa hQf hd hJda hHda hJds hHds
    (fun x => (hk x).2.2.2.2.2.2.2.some)
  exact ⟨R, ⟨e⟩⟩

/-- The product of the local kernels represents the global stack kernel. -/
theorem picardDiscProduct : PicardDiscProductStatement.{u} :=
  picardDiscProduct_of picardDiscReductionOfFiniteType

end Langlands.Ngo.Hitchin
