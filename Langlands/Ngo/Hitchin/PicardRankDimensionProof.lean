import Langlands.Ngo.Hitchin.PicardRankDimension
import Langlands.Ngo.Hitchin.FramingRankProof
import Langlands.Ngo.Hitchin.PicardAffineRankIffProof

/-! # Computing the abelian dimension on a presentation -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AbelianScheme

namespace Langlands.Ngo.Hitchin

theorem picardRankDimension : PicardRankDimensionStatement.{u} := by
  intro Ω _ _ X J _ _ δ hδ P F f d r hd ha hr
  obtain ⟨P₀, a, h₀⟩ := hδ
  have hP := UnframedPicardRepresentation.transfer_ranks (P := P₀) (Q := P) h₀
  have hs : Smooth F.X.hom := SmoothOfRelativeDimension.smooth d _
  have compare (b t : ℕ) (h : HasChevalleyRanks F b t) : b = a ∧ t = r + δ :=
    framingRank Ω F P.group hs P.smooth f r ha hr b t a δ h hP
  obtain ⟨b, t, ht⟩ := exists_chevalleyRanks F hs
  obtain ⟨rfl, rfl⟩ := compare b t ht
  refine ⟨_, ?_, hP, fun b t => ⟨compare b t, ?_⟩⟩
  · obtain ⟨A, i, hi, -, -⟩ := exists_commutative_identityComponent F hs
    have : ConnectedSpace A.X.left :=
      RelativeIdentityComponent.connectedSpace_of_isRelativeIdentityComponent hi
    have : IsOpenImmersion (CommGroupScheme.groupHom i).hom.hom.left := hi.isOpenImmersion
    have hA : SmoothOfRelativeDimension d A.X.hom := by
      rw [← Over.w (CommGroupScheme.groupHom i).hom.hom]
      simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + d)
        ((CommGroupScheme.groupHom i).hom.hom.left ≫ F.X.hom))
    have he := RelativeRoot.relativeDimension_eq _ hA
      (GeometricChevalley.on_component (i := i) hi hs ht).2
    omega
  · rintro ⟨rfl, rfl⟩
    exact ht

end Langlands.Ngo.Hitchin
