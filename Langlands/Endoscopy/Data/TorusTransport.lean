import Langlands.Endoscopy.Data.TorusElement
import Langlands.Endoscopy.LocalDuality.TorusCup
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters

/-! # Transport of the endoscopic point across an isomorphism of tori -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000


namespace Langlands.Endoscopy.Data

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.TorusPointsTensorGalois LocalDuality Parameter
open scoped _root_.CategoryTheory.MonObj

attribute [local instance] evaluationTopology

universe u v

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {T U : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Pullback of dual characters along the cocharacter map of a torus morphism. -/
def torusDualMap (f : T ⟶ U) : (Multiplicative (cocharacterLattice (baseChanged F K U)) →* ℂˣ) →* (Multiplicative (cocharacterLattice (baseChanged F K T)) →* ℂˣ) where
  toFun z := z.comp (CommGroupScheme.postcompose
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f)
    (Gm (Spec (CommRingCat.of K)))).toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

theorem torusDualMap_apply (f : T ⟶ U) (z : Multiplicative (cocharacterLattice (baseChanged F K U)) →* ℂˣ) (x : cocharacterLattice (baseChanged F K T)) :
    torusDualMap F K f z (ofAdd x) =
      z (ofAdd (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f)) := rfl

theorem continuous_torusDualMap (f : T ⟶ U) : Continuous (torusDualMap F K f) := by
  have h : Continuous (fun (χ : Multiplicative (cocharacterLattice (baseChanged F K U)) →* ℂˣ) (y : cocharacterLattice (baseChanged F K U)) => χ (ofAdd y)) :=
    continuous_induced_dom
  apply continuous_induced_rng.mpr
  exact continuous_pi fun y => (continuous_apply
    (y ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f)).comp h

theorem torusDualMap_comp {V : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ U)
    (g : U ⟶ V) (z : Multiplicative (cocharacterLattice (baseChanged F K V)) →* ℂˣ) :
    torusDualMap F K f (torusDualMap F K g z) = torusDualMap F K (f ≫ g) z := by
  apply MonoidHom.ext
  intro x
  change torusDualMap F K f _ (ofAdd x.toAdd) = torusDualMap F K _ _ (ofAdd x.toAdd)
  rw [torusDualMap_apply, torusDualMap_apply, torusDualMap_apply, Category.assoc, Functor.map_comp]

theorem torusDualMap_id (z : Multiplicative (cocharacterLattice (baseChanged F K T)) →* ℂˣ) : torusDualMap F K (𝟙 T) z = z := by
  apply MonoidHom.ext
  intro x
  change torusDualMap F K _ _ (ofAdd x.toAdd) = _
  rw [torusDualMap_apply, CategoryTheory.Functor.map_id, Category.comp_id, ofAdd_toAdd]

theorem torusDualMap_action (f : T ⟶ U) (σ : K ≃ₐ[F] K) (z : Multiplicative (cocharacterLattice (baseChanged F K U)) →* ℂˣ) :
    torusDualMap F K f (z.comp (torusAction F K U σ).toAddMonoidHom.toMultiplicative) =
      (torusDualMap F K f z).comp (torusAction F K T σ).toAddMonoidHom.toMultiplicative := by
  apply MonoidHom.ext
  intro x
  exact congrArg (fun y => z (ofAdd y))
    (cocharacterLattice.galoisRepresentation_postcompose F K f σ x.toAdd)

namespace DualTorusEmbedding

variable {W : Type v} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {b : W → ComplexGL L.n} {D : EndoscopicDatum L b}
  (e : DualTorusEmbedding D (cocharacterLattice (baseChanged F K U))) (i : T ≅ U)

/-- Write the same dual embedding in the coordinates of an isomorphic torus. -/
def ofIso : DualTorusEmbedding D (cocharacterLattice (baseChanged F K T)) where
  hom := e.hom.comp (torusDualMap F K i.inv)
  continuous := e.continuous.comp (continuous_torusDualMap F K i.inv)
  injective := by
    intro x y h
    have hh := congrArg (torusDualMap F K i.hom) (e.injective h)
    rwa [torusDualMap_comp, torusDualMap_comp, i.hom_inv_id, torusDualMap_id,
      torusDualMap_id] at hh
  le_dual := by
    rintro _ ⟨z, rfl⟩
    exact e.le_dual ⟨torusDualMap F K i.inv z, rfl⟩
  centralizer_le g hg hc := by
    obtain ⟨z, rfl⟩ := e.centralizer_le g hg (fun z => by
      have h := hc (torusDualMap F K i.hom z)
      rwa [MonoidHom.comp_apply, torusDualMap_comp, i.inv_hom_id, torusDualMap_id] at h)
    exact ⟨torusDualMap F K i.hom z, by
      rw [MonoidHom.comp_apply, torusDualMap_comp, i.inv_hom_id, torusDualMap_id]⟩
  s_mem_dual := e.s_mem_dual

theorem ofIso_sT : (ofIso F K (U := U) e i).sT = torusDualMap F K i.hom e.sT := by
  symm
  apply ((ofIso F K (U := U) e i).eq_sT_iff _).mpr
  change e.hom (torusDualMap F K i.inv (torusDualMap F K i.hom e.sT)) = _
  rw [torusDualMap_comp, i.inv_hom_id, torusDualMap_id, e.hom_sT]

theorem ofIso_realizes {w : W} {σ : K ≃ₐ[F] K}
    (he : e.Realizes w (torusAction F K U σ).toAddMonoidHom) :
    (ofIso F K (U := U) e i).Realizes w (torusAction F K T σ).toAddMonoidHom := by
  obtain ⟨g, hg, h⟩ := he
  refine ⟨g, hg, fun z => ?_⟩
  change e.hom (torusDualMap F K i.inv _) = g * e.hom (torusDualMap F K i.inv z) * g⁻¹
  rw [torusDualMap_action, h]

theorem ofIso_killsCenter (y : cocharacterLattice (baseChanged F K T))
    (hy : e.KillsCenter (y ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map i.hom)) :
    (ofIso F K (U := U) e i).KillsCenter y := by
  intro z hz
  have h := hy (torusDualMap F K i.inv z) hz
  change torusDualMap F K i.hom (torusDualMap F K i.inv z) (ofAdd y) = 1 at h
  rwa [torusDualMap_comp, i.hom_inv_id, torusDualMap_id] at h

end DualTorusEmbedding
end Langlands.Endoscopy.Data
