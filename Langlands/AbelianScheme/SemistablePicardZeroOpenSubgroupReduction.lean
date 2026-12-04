import Langlands.AbelianScheme.SemistablePicardZeroAlgebraicSpaceStatement
import Langlands.AbelianScheme.SemistablePicardZeroOpenSubgroupStatement
import Langlands.AlgebraicGeometry.AlgebraicSpace.DiscreteValuationGroupSpaceSchemeStatement

/-! # Representing the open identity component of the Picard functor -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.AlgebraicSpace in
/-- The Picard identity component as an algebraic space and the scheme representability
theorem over a discrete valuation ring imply the open subgroup theorem. -/
theorem semistablePicardZeroOpenSubgroup_of_algebraicSpace
    (hPic : SemistablePicardZeroAlgebraicSpaceStatement.{u})
    (hScheme : DiscreteValuationGroupSpaceSchemeStatement.{u}) :
    SemistablePicardZeroOpenSubgroupStatement.{u} := by
  intro V _ _ _ X x hx
  obtain ⟨H, G, isoH, ψ, hOpen, hHom, hSpace, hSep, hAtlas, hFibres⟩ := hPic V X x hx
  let F := G ⋙ forget₂ CommGrpCat GrpCat
  obtain ⟨P, hPsm, hPsep, hPqc, ⟨R⟩⟩ := hScheme V H F ⟨isoH⟩ hSpace hSep hAtlas
  let e := (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _ R)
  let R' : (G ⋙ forget CommGrpCat).RepresentableBy P := R.ofIso isoH.symm
  let := CommGrpObj.ofRepresentableBy P G R'
  let Pgrp : CommGroupScheme (Spec (.of V)) := { X := P, comm := inferInstance }
  refine ⟨Pgrp, e.hom ≫ ψ, hPsm, hPsep, hPqc, ⟨?_⟩, ?_, ?_⟩
  · intro K _ t Q a b h
    apply h.isoPullback.hom.homeomorph.connectedSpace_iff.mpr
    apply hFibres K t ((Over.pullback t).obj P)
    exact ⟨(Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _).symm
      (representedBaseChangeIso t P e)⟩
  · unfold Langlands.AlgebraicGeometry.AlgebraicSpace.IsOpenImmersion at *
    exact MorphismProperty.RespectsIso.precomp _ e.hom _ hOpen
  · intro T
    obtain ⟨h, hh⟩ := hHom T
    let θ : (T ⟶ P) →* G.obj (op T) :=
      MonoidHom.mk' R'.homEquiv (fun a b => by
        change R'.homEquiv (lift a b ≫ R'.homEquiv.symm
          (R'.homEquiv (fst P P) * R'.homEquiv (snd P P))) = _
        rw [R'.homEquiv_comp, Equiv.apply_symm_apply]
        change (G.map (lift a b).op) (R'.homEquiv (fst P P) * R'.homEquiv (snd P P)) = _
        rw [map_mul]
        change (G ⋙ forget CommGrpCat).map (lift a b).op (R'.homEquiv (fst P P)) *
          (G ⋙ forget CommGrpCat).map (lift a b).op (R'.homEquiv (snd P P)) = _
        rw [← R'.homEquiv_comp, ← R'.homEquiv_comp, lift_fst, lift_snd])
    refine ⟨h.comp θ, fun a => ?_⟩
    change h (R'.homEquiv a) = ψ.app (op T) (R.homEquiv a)
    rw [hh]
    change ψ.app (op T) (isoH.hom.app (op T) (isoH.inv.app (op T) (R.homEquiv a))) = _
    rw [Iso.inv_hom_id_app_apply]

end Langlands.AbelianScheme
