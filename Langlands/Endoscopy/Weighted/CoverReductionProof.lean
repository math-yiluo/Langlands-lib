import Langlands.Endoscopy.Weighted.CoverReduction
import Langlands.Endoscopy.Weighted.CoverProductEtale
import Langlands.Endoscopy.Weighted.CoverCentralLie
import Langlands.Endoscopy.Weighted.CoverIntegralFibers

/-! # Central product reduction for a simply connected derived cover -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000

/-- The integral product with the common central torus realizes the reduction
at the Waldspurger group bound. -/
theorem coverReduction_proof : CoverReductionStatement.{u} := by
  intro F _ _ _ _ _ G D H _ _ d π hc M N hM hN hih _ hb
  obtain ⟨ih⟩ := hih
  obtain ⟨T, t, ht, hT, htclosed, hη, O, it, hit, hO, hp⟩ :=
    IntegralIsogeny.exists_torus hc hM hN ih
  have hG := (hM.isConnectedReductive_algebraMap F).of_iso M.genericIso.symm
  have hZ := (hO.isConnectedReductive_algebraMap F).of_iso O.genericIso.symm
  have hH := (hN.isConnectedReductive_algebraMap F).of_iso N.genericIso.symm
  have := hG.smooth
  have := hZ.smooth
  have := hH.smooth
  have := hZ.isAffineHom
  have het := cover_product_etale hc hM hN hO hb ht htclosed hη it ih hit hp
  let g := ModelReduction.ofSmooth M hM.smooth
  let a := ModelReduction.ofSmooth O hO.smooth
  let b := ModelReduction.ofSmooth N hN.smooth
  let r := IntegralModel.residueBaseMap (↥𝒪[F])
  have hr : IsCentral it.specialFibreMap := hit.baseChange r
  have hres : IsIsogeny (prodHom it.specialFibreMap ih.specialFibreMap (hr.commute_values _)) :=
    CoverProduct.baseChange_isogeny it.hom ih.hom hit r hp
  let : Fintype 𝓀[F] := Fintype.ofFinite _
  exact ⟨{
    Z := T
    torus := hT
    z := t
    central := ht
    closed := htclosed
    lie := CoverDifferential.central_range hc ht hη
    O := O
    reductive := hO
    iz := it
    ih := ih
    g := g
    zmodel := a
    h := b
    iso := CoverProduct.residue (AlgebraicClosure 𝓀[F]) it.specialFibreMap ih.specialFibreMap hr hres
    residue := fun _ _ => rfl
    f := CoverProduct.multiply t (π ≫ d) ht _
    prod := fun _ _ => rfl
    fibers := CoverProduct.integralFibers it ih ht hit hp.1 het g a b }⟩

end Langlands.Endoscopy.Weighted.RationalLie
