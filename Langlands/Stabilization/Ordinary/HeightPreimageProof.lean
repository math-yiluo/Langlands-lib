import Langlands.Stabilization.Ordinary.HeightImageProof
import Langlands.Global.AdelicIwasawaHeight

/-! # Lifting the height condition through an auxiliary extension -/

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.HeightRows

/-- In the elliptic comparison, central height of an image forces central height of
its auxiliary preimage. -/
theorem heightPreimage : HeightPreimageStatement := by
  intro F _ _ S d Z R ζ T V _hell hc y x
  obtain ⟨hchar, hsurj, hker⟩ := hc
  obtain ⟨j, x⟩ := x
  obtain ⟨i, rfl⟩ : ∃ i, S.G.indices V i = j := S.G.onto V j
  intro himg hx
  change x ∈ Z.domain V (S.G.indices V i) at hx
  change y ∈ T.central.torus.domain V (T.aux.H.indices V T.aux.index)
  rw [GlobalCentralTorus.domain_indices_any] at hx ⊢
  obtain ⟨p, hp, hinj⟩ := hchar i
  obtain ⟨z, hz⟩ := hx
  change realCharacterDualMap F _ _ (Z.embed i) z = (S.G.height V i x).toAdd at hz
  obtain ⟨b, hb⟩ := hsurj z
  let H := (T.aux.H.height V T.aux.index y).toAdd
  let e := realCharacterDualMap F _ _ (T.central.torus.embed T.aux.index)
  have hk : H - e b ∈ LinearMap.ker (realCharacterDualMap F _ _ T.aux.projection) := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    have h := hp.central_eq b
    rw [hb, hz, hp.height_eq V y x himg] at h
    exact hinj h
  obtain ⟨c, hc⟩ := hker hk
  refine ⟨realCharacterDualMap F _ _ (CommGroupScheme.groupHom T.central.inject) c + b, ?_⟩
  change realCharacterDualMap F _ _ (T.central.torus.embed T.aux.index)
    (realCharacterDualMap F _ _ (CommGroupScheme.groupHom T.central.inject) c + b) = H
  rw [map_add, realCharacterDualMap_comp_apply, T.central.inject_embed, hc]
  exact sub_add_cancel H (e b)

end Langlands.Stabilization.Ordinary.HeightRows
