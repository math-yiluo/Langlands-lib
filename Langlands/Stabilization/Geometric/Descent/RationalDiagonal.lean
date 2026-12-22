import Langlands.Stabilization.Geometric.Descent.StableLocalization

/-! # Localization of the quotient of rational centralizer points -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison GroupScheme.IdentityComponent

variable {F : Type u} [Field F] [NumberField F] (Q : GlobalKGroup F) (S : Finset (Place F))
    (i : Q.Index) (s : (Q.component i).points)

/-- Localize an actual centralizer point using the centralizer comparison isomorphisms. -/
def centralizerDiagonal : rationalPoints (fullCentralizer (Q.component i).reductive s).group →*
    LocalCentralizerPoints (Q.rationalAt S i s) :=
  MonoidHom.pi fun v : S => (rationalPoints.map (centralizerIso (Q.component i).reductive
    ((Q.localGroup v.val).component (Q.indices S i v)).reductive s
    ((Q.localization v.val).component i).iso).hom).comp
      (rationalExtend F (AtPlace F v.val) (fullCentralizer (Q.component i).reductive s).group)

theorem centralizerDiagonal_inclusion
    (c : rationalPoints (fullCentralizer (Q.component i).reductive s).group) :
    localCentralizerInclusion (Q.rationalAt S i s) (centralizerDiagonal Q S i s c) =
      Q.rationalAt S i (rationalPoints.map (fullCentralizer (Q.component i).reductive s).hom c) := by
  funext v
  let e := ((Q.localization v.val).component i).iso
  let h := ((Q.localGroup v.val).component (Q.indices S i v)).reductive
  change rationalPoints.map (fullCentralizer h _).hom
    (rationalPoints.map (centralizerIso (Q.component i).reductive h s e).hom
      (rationalExtend F (AtPlace F v.val) (fullCentralizer (Q.component i).reductive s).group c)) =
    rationalPoints.map e.hom (rationalExtend F (AtPlace F v.val) _
      (rationalPoints.map (fullCentralizer (Q.component i).reductive s).hom c))
  rw [rationalExtend_map]
  have hcomp := congrArg (fun f => rationalPoints.map f
    (rationalExtend F (AtPlace F v.val) (fullCentralizer (Q.component i).reductive s).group c))
    (centralizerIso_fac (Q.component i).reductive h s e)
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using hcomp

theorem stableDiagonal_projection
    (c : rationalPoints (fullCentralizer (Q.component i).reductive s).group) :
    stableDiagonal Q S i s (componentMap (Q.component i).reductive s
      (rationalComponentProjection (fullCentralizer (Q.component i).reductive s).group c)) =
    localComponentMap (Q.rationalAt S i s) (localComponentProjection (Q.rationalAt S i s)
      (centralizerDiagonal Q S i s c)) := by
  funext v
  exact (Components.model (fullCentralizer (Q.component i).reductive s).group).extendPoints_projection
    (Components.model _)
    (centralizerIso (Q.component i).reductive
      ((Q.localGroup v.val).component (Q.indices S i v)).reductive s
      ((Q.localization v.val).component i).iso) c

theorem stableDiagonal_mem_range (a : RationalComponents (Q.component i).reductive s) :
    stableDiagonal Q S i s (componentMap (Q.component i).reductive s a) ∈
      (localComponentMap (Q.rationalAt S i s)).range := by
  obtain ⟨c, rfl⟩ := rationalComponentProjection_surjective _ a
  exact ⟨_, (stableDiagonal_projection Q S i s c).symm⟩

/-- Global represented components embed diagonally in the locally represented ones
for a nonempty set of places. The map itself is defined also for the empty set. -/
def rationalDiagonal : RationalComponents (Q.component i).reductive s →*
    LocalRationalComponents (Q.rationalAt S i s) where
  toFun a := (stableDiagonal_mem_range Q S i s a).choose
  map_one' := by
    apply localComponentMap_injective
    rw [(stableDiagonal_mem_range Q S i s 1).choose_spec, map_one, map_one, map_one]
  map_mul' a b := by
    apply localComponentMap_injective
    rw [(stableDiagonal_mem_range Q S i s (a * b)).choose_spec, map_mul, map_mul, map_mul,
      (stableDiagonal_mem_range Q S i s a).choose_spec, (stableDiagonal_mem_range Q S i s b).choose_spec]

theorem localComponentMap_rationalDiagonal (a : RationalComponents (Q.component i).reductive s) :
    localComponentMap (Q.rationalAt S i s) (rationalDiagonal Q S i s a) =
      stableDiagonal Q S i s (componentMap (Q.component i).reductive s a) :=
  (stableDiagonal_mem_range Q S i s a).choose_spec

theorem rationalDiagonal_projection
    (c : rationalPoints (fullCentralizer (Q.component i).reductive s).group) :
    rationalDiagonal Q S i s (rationalComponentProjection (fullCentralizer (Q.component i).reductive s).group c) =
      localComponentProjection (Q.rationalAt S i s) (centralizerDiagonal Q S i s c) := by
  apply localComponentMap_injective
  rw [localComponentMap_rationalDiagonal, stableDiagonal_projection]

theorem rationalDiagonal_injective (hS : S.Nonempty) :
    Function.Injective (rationalDiagonal Q S i s) := by
  intro a b h
  apply componentMap_injective (Q.component i).reductive s
  apply stableDiagonal_injective Q S i s hS
  rw [← localComponentMap_rationalDiagonal, ← localComponentMap_rationalDiagonal, h]

/-- Transport to a chosen tuple of components in the central quotient. -/
def rationalDiagonalAt (p : Q.Points S) (hp : p = ⟨Q.indices S i, Q.rationalAt S i s⟩) :
    RationalComponents (Q.component i).reductive s →* LocalRationalComponents p.2 := by
  subst p
  exact rationalDiagonal Q S i s

theorem rationalDiagonalAt_injective (p : Q.Points S) (hp : p = ⟨Q.indices S i, Q.rationalAt S i s⟩)
    (hS : S.Nonempty) : Function.Injective (rationalDiagonalAt Q S i s p hp) := by
  subst p
  exact rationalDiagonal_injective Q S i s hS

theorem localComponentMap_rationalDiagonalAt (p : Q.Points S)
    (hp : p = ⟨Q.indices S i, Q.rationalAt S i s⟩)
    (a : RationalComponents (Q.component i).reductive s) :
    localComponentMap p.2 (rationalDiagonalAt Q S i s p hp a) =
      stableDiagonalAt Q S i s p hp (componentMap (Q.component i).reductive s a) := by
  subst p
  exact localComponentMap_rationalDiagonal Q S i s a

end Langlands.Stabilization.Geometric.Descent
