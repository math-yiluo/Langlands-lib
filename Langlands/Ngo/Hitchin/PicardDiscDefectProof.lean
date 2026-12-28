import Langlands.Ngo.Hitchin.PicardDiscProductProof
import Langlands.Ngo.Hitchin.CameralPicardDefectProof

/-! # The dimension of the stack kernel as the sum of the local dimensions: proof -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

section Defect

local instance : MorphismProperty.ContainsIdentities (@Smooth : MorphismProperty Scheme.{u}) :=
  ⟨fun _ => inferInstance⟩

/-- The dimension count follows from the product description: the representing
group is isomorphic to `∏ₓ Q x`, whose dimension is `∑ₓ n x` by
`PicardDisc.product_dimension`, and which is smooth since every `Q x` is. -/
theorem picardDiscDefect_of (h : PicardDiscProductStatement.{u}) : PicardDiscDefectStatement.{u} := by
  intro k _ X _ _ Ω _ _ t J H j hJa hHa hJs hHs V hV S hS Q n hQ hn
  have hA (x : S) : IsAffineHom (Q x).X.hom := by
    obtain ⟨_, -, _, _, _, _, _, hax, -⟩ := hQ x
    exact hax
  have hT (x : S) : Smooth (Q x).X.hom := by
    obtain ⟨_, -, _, _, _, _, _, _, hsx, -⟩ := hQ x
    exact hsx
  obtain ⟨R, ⟨e⟩⟩ := h k X Ω t j hJa hHa hJs hHs V hV S hS Q hQ
  let e' := (Grp.forget _).mapIso e
  refine ⟨⟨R, ?_⟩, R, ?_, ⟨e⟩⟩
  · exact (((Over.forget _).mapIso e').hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
      _).trans (PicardDisc.product_dimension Q hA hT n hn)
  · exact (MorphismProperty.overObj (@Smooth : MorphismProperty Scheme.{u})).prop_of_iso e'.symm
      (prop_pi_hom @Smooth Q hT)

end Defect

/-- The global defect is the sum of the dimensions of the local kernels. -/
theorem picardDiscDefect : PicardDiscDefectStatement.{u} :=
  picardDiscDefect_of picardDiscProduct

end Langlands.Ngo.Hitchin
