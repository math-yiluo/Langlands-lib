import Langlands.Stabilization.Local.EpsilonMap

/-! # Additive changes of the height coordinates for the local map -/

noncomputable section
namespace Langlands.Stabilization.Local
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm

universe u v w v' z t
variable (M : LeviChart.{u,v,w}) {A : Type v'} [AddCommGroup A] (e : M.A ≃+ A)

def LeviChart.reindexHeight : HeightChart M.G A where
  linear := e.toAddMonoidHom.comp M.height.linear
  origin := e M.height.origin
  loc := M.height.loc.comp e

/-- The compact orbital integrals and their measures are unchanged. -/
def LeviChart.reindex : LeviChart.{u,v',w} where
  G := M.G
  A := A
  height := M.reindexHeight e
  Index := M.Index
  orb := {
    haar := M.orb.haar
    ht := e ∘ M.orb.ht
    value := M.orb.value
    atHeight := by
      intro i b f
      have h : (M.reindexHeight e).compactCut b f = M.height.compactCut (b ∘ e) f := by
        apply Subtype.ext
        funext g
        change b (e M.height.origin + e (M.height.linear (Additive.ofMul g))) * f g =
          b (e (M.height.origin + M.height.linear (Additive.ofMul g))) * f g
        rw [map_add]
      rw [h]
      exact M.orb.atHeight i (b ∘ e) f }

/-- Transport of both almost compact spaces, preserving the underlying functions. -/
structure HeightChange where
  test : M.height.ac ≃ₗ[ℂ] (M.reindex e).height.ac
  val : ∀ f, (test f).val = f.val
  classes : M.orb.almost.Q ≃ₗ[ℂ] (M.reindex e).orb.almost.Q
  classOf : ∀ f, classes (M.orb.almost.classOf f) = (M.reindex e).orb.almost.classOf (test f)
  eval : ∀ i x, (M.reindex e).orb.almost.eval i (classes x) = M.orb.almost.eval i x
  compact : ∀ f, classes (M.orb.ofCompact f) = (M.reindex e).orb.ofCompact f
  component : ∀ a x, (M.reindex e).orb.component (e a) (classes x) = M.orb.component a x

namespace Epsilon

def Parameters.reindex {M : LeviChart.{u,v,w}} {Y : Type z} [TopologicalSpace Y]
    {p : M.Index → Y} (P : Parameters M p) (e : M.A ≃+ A) :
    Parameters (M.reindex e) p where
  invariant := P.invariant
  continuous := P.continuous
  fibre := P.fibre
  height := e ∘ P.height
  loc := P.loc.comp e
  factor i := congrArg e (P.factor i)

def HeightChangeStatement : Prop :=
  QuotientStatement.{u,w} →
  ∀ (M : LeviChart.{u,v,w}) {A : Type v'} [AddCommGroup A] (e : M.A ≃+ A),
    Nonempty (HeightChange M e) ∧
    ∀ (T : HeightChange M e) (B : Tests.{u,w}) {Y : Type z} [TopologicalSpace Y]
      (p : M.Index → Y) {Z : Type t} [TopologicalSpace Z] (q : B.Index → Z)
      (X : Set Z) (V : Set M.Index) (I IE : Dist M.orb.compact →ₗ[ℂ] Dist B)
      (P : Parameters M p) (θ : B.Q →ₗ[ℂ] M.orb.almost.Q)
      (ε : tests00 B q X →ₗ[ℂ] M.orb.almost.Q),
      Realizes M B p q X V I IE P θ ε →
      Realizes (M.reindex e) B p q X V I IE (P.reindex e)
        (T.classes.toLinearMap.comp θ) (T.classes.toLinearMap.comp ε)

end Epsilon
end Langlands.Stabilization.Local
