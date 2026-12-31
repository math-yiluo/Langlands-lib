import Langlands.Endoscopy.Weighted.FacetLatticeWalls
import Langlands.Endoscopy.Weighted.FacetHeckeWalls

/-! # Transporting the full alcove fixer and computing the lifted index -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {t : Transport R k} {v₀ p : ToralPoint D ℚ} {n : t.iwahoriWeyl v₀} {g : rationalPoints C.G}

/-- A lift conjugates the full pointwise fixer onto the pointwise fixer
of the image alcove. -/
theorem Chart.Lifts.map_alcoveFixer (hg : C.Lifts t n g) (hc : C.Realizes t)
    (f : C.Coordinates) (hp : t.Position p) :
    (C.alcoveFixer t p).map (MulAut.conj g).toMonoidHom = C.alcoveFixer t (n.val p) := by
  ext a
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, Chart.mem_alcoveFixer_iff,
    Chart.mem_alcoveFixer_iff]
  have h (v : ToralPoint D ℚ) (hv : t.Position v) :
      C.Fixes v (g⁻¹ * a * g) ↔ C.Fixes (n.val v) a := by
    rw [← Chart.carries_self_iff, ← Chart.carries_self_iff]
    have hm := hg v hv
    constructor
    · intro h'
      simpa [mul_assoc] using (hm.symm.trans h').trans hm
    · intro h'
      simpa [mul_assoc] using (hm.trans h').trans hm.symm
  constructor
  · intro ha v hv hs
    have hz : t.Position (n.val.symm v) := Transport.position_iwahoriWeyl n⁻¹ hv
    have hs' : t.SameAlcove p (n.val.symm v) :=
      (hg.sameAlcove_iff hc f hp hz).mp (by rwa [Equiv.apply_symm_apply])
    simpa only [Equiv.apply_symm_apply] using (h _ hz).mp (ha _ hz hs')
  · intro ha v hv hs
    exact (h _ hv).mpr (ha _ (Transport.position_iwahoriWeyl n hv)
      ((hg.sameAlcove_iff hc f hp hv).mpr hs))

/-- Reduce the lifted index formula to directed alcove indices and the
product at one position. -/
theorem iwahoriIndex_of_alcoveIndex (alcove : AlcoveIndexStatement.{i,x,y,r,u})
    (wall : WallProductStatement.{i,x,y,r,u}) : IwahoriIndexStatement.{i,x,y,r,u,w} := by
  intro D I R S k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ c₀ N hp hn _ _ hc _ Y n g hg
  have hq := (hg.regular_iff Y.realizes Y.f hc.1).mpr hc
  rw [hg.map_alcoveFixer Y.realizes Y.f hc.1, alcove Y.realizes hp hn Y.words Y.f hc hq]
  exact Iwahori.lattice_wall_product wall hp hn Y.words Y.realizes Y.f hc hq

end Langlands.Endoscopy.Weighted.Facet
