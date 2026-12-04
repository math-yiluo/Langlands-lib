import Langlands.AbelianScheme.SemistablePicardIdentityClosedEqualizer
import Langlands.AbelianScheme.SemistablePicardSmoothSpace
import Langlands.AlgebraicGeometry.Picard.SmoothFieldPicardRestriction
import Langlands.AlgebraicGeometry.AlgebraicSpace.ActionQuotientFinitenessProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.AffineFiniteTypePullbacks
import Langlands.AlgebraicGeometry.AlgebraicSpace.OpenSubspaceGeometry
import Langlands.AlgebraicGeometry.AlgebraicSpace.OpenSubfunctorPoints
import Langlands.AlgebraicGeometry.AlgebraicSpace.SmoothGroupFibreIdentityProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.SmoothRelationQuotientReduction

/-! # Separatedness of the semistable Picard identity subfunctor -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.AlgebraicSpace.ActionQuotientFiniteness (relative_prod_map)

/-- The Picard identity subfunctor of a semistable curve over a DVR has closed diagonal. -/
theorem semistablePicardZeroSeparated : SemistablePicardZeroSeparatedStatement.{u} := by
  intro V _ _ _ X f hf A hOpen hId
  have : IsProper f := hf.1
  obtain ⟨hDiag, U, a, ha, hs, hU⟩ := semistablePicardSmoothSpace hf
  let := hU
  let S := Spec (.of V)
  let G := picardFunctorGrp f
  have hField (K : Type u) [Field K] (t : Spec (.of K) ⟶ S) :
      ∃ Q : Over (Spec (.of K)), Smooth Q.hom ∧
        Nonempty (((restrictPresheaf t).obj (picardFunctor f).obj).RepresentableBy Q) :=
    smoothFieldPicardRestriction f a ha hs K t
  obtain ⟨B, hB, hGroups, hAtlas, hBIdentity⟩ :=
    smoothGroupFibreIdentity V G ⟨U, a, ha, hs, hU⟩ hField
  have hAB : A = B := by
    apply OpenSubfunctorPoints.eq_of_field_tests hOpen hB
    intro K _ t
    obtain ⟨Q, hQ, ⟨r⟩⟩ := hField K t
    let C := Over.mk (𝟙 (Spec (.of K)))
    have hC : (Over.map t).obj C = Over.mk t := by
      change Over.mk (𝟙 _ ≫ t) = Over.mk t
      rw [Category.id_comp]
    suffices h : A.obj (op ((Over.map t).obj C)) = B.obj (op ((Over.map t).obj C)) from
      hC ▸ h
    ext x
    let v := r.homEquiv.symm x
    rw [← r.homEquiv.apply_symm_apply x]
    exact (hId K t Q r hQ C v).trans (hBIdentity K t Q r hQ C v).symm
  subst B
  let Y : Langlands.AlgebraicGeometry.AlgebraicSpace S := ⟨picardFunctor f, hDiag, U, a, ha, hs⟩
  let P := OpenSubspaceGeometry.openSubspace Y A hOpen
  obtain ⟨W, b, hb, hbs, hW, _⟩ := hAtlas
  have : LocallyOfFiniteType W.hom := inferInstance
  let T := W ⨯ W
  have : LocallyOfFiniteType T.hom := locallyOfFiniteType_slice_product W W
  have : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
  let F := A.toFunctor
  let J := schemeYoneda S
  let α : J.obj T ⟶ F := J.map prod.fst ≫ b
  let β : J.obj T ⟶ F := J.map prod.snd ≫ b
  let e : J.obj T ≅ J.obj W ⨯ J.obj W := PreservesLimitPair.iso J W W
  have he : prod.lift α β = e.hom ≫ prod.map b b := by
    apply prod.hom_ext
    · rw [prod.lift_fst, Category.assoc]
      exact (prodComparison_fst_assoc J W W b).symm.trans
        (congrArg (fun a => e.hom ≫ a) (prod.map_fst b b).symm)
    · rw [prod.lift_snd, Category.assoc]
      exact (prodComparison_snd_assoc J W W b).symm.trans
        (congrArg (fun a => e.hom ≫ a) (prod.map_snd b b).symm)
  have hE : IsEtale (prod.lift α β) := by
    rw [he]
    change (MorphismProperty.inverseImage (@Etale.{u}) (Over.forget S)).relative J _
    exact MorphismProperty.RespectsIso.precomp _ _ _
      (relative_prod_map (@Etale.{u}) hb hb)
  have hS : IsSurjective (prod.lift α β) := by
    rw [he]
    change (MorphismProperty.inverseImage (@Surjective.{u}) (Over.forget S)).relative J _
    exact MorphismProperty.RespectsIso.precomp _ _ _
      (relative_prod_map (@Surjective.{u}) hbs hbs)
  have hRep : HasRepresentableDiagonal F := P.hasRepresentableDiagonal
  have hMon : (MorphismProperty.inverseImage (MorphismProperty.monomorphisms Scheme.{u})
      (Over.forget S)).relative J (diag F) := by
    refine ⟨hRep, ?_⟩
    intro T₀ E a₀ b₀ p h
    have : Mono p := J.mono_of_mono_map h.mono_snd_of_mono
    exact inferInstanceAs (Mono p.left)
  let x := uliftYonedaEquiv α
  let y := uliftYonedaEquiv β
  obtain ⟨Z, i, hi, hm⟩ := exists_representsEqualizer_of_relative_diag hMon x y
  have : Mono i.left := hm
  have : Mono i := Over.mono_of_mono_left i
  have hxy : RepresentsEqualizer (F := (picardFunctor f).obj) i x.val y.val := by
    intro V₀ j
    exact (hi j).trans Subtype.val_injective.eq_iff.symm
  obtain ⟨H, hH⟩ := hGroups (op T)
  let x₀ : G.obj (op T) := x.val
  let y₀ : G.obj (op T) := y.val
  let d : G.obj (op T) := x₀ * y₀⁻¹
  have hd : d ∈ A.obj (op T) := by
    have hx : x₀ ∈ (H : Set (G.obj (op T))) := hH ▸ x.property
    have hy : y₀ ∈ (H : Set (G.obj (op T))) := hH ▸ y.property
    rw [hH]
    exact H.mul_mem hx (H.inv_mem hy)
  have hClosed := semistablePicardIdentityClosedEqualizer hf hId hField (T := T) x₀ y₀ hd i hxy
  have hAgree : J.map i ≫ α = J.map i ≫ β := by
    have hEq := (hi i).mp ⟨𝟙 _, Category.id_comp _⟩
    apply uliftYonedaEquiv.injective
    exact (uliftYonedaEquiv_naturality α i.op).symm.trans
      (hEq.trans (uliftYonedaEquiv_naturality β i.op))
  have hPull := isPullback_diag_of_isLimit_fork (RepresentsEqualizer.isLimitFork α β hi hAgree)
  exact relative_of_isEtale_isSurjective (@_root_.AlgebraicGeometry.IsClosedImmersion.{u})
    hRep hE hS (J.map i ≫ α) i hPull hClosed

end Langlands.AbelianScheme
