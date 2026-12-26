import Langlands.Stabilization.Global.HeckePureTensors
import Langlands.TraceFormula.TwistedDiscrete.Selection

/-! # Occurrence of local factors at a spherical level -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Archimedean
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global

universe z t

namespace TestAction

variable {A : Type} [Group A] [TopologicalSpace A] {M : HaarData A}
  {Q : Submodule ℂ (A → ℂ)} (R : TestAction.{z} M Q)

/-- The underlying representation, for the spherical character condition. -/
def algebraic : Representation ℂ A R.V :=
  ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp R.π

def PreservesInner : Prop :=
  ∀ g x y, Inner.inner ℂ (R.π g x) (R.π g y) = Inner.inner ℂ x y

/-- A nonzero continuous multilinear intertwiner into the outside fixed space. -/
def OccursAt {S : Type} [Fintype S] {H : S → Type} [∀ v, Group (H v)]
    [∀ v, TopologicalSpace (H v)] {N : ∀ v, HaarData (H v)}
    {D : ∀ v, Submodule ℂ (H v → ℂ)} (P : ∀ v, TestAction.{t} (N v) (D v))
    (U : Set A) (i : (∀ v, H v) → A) : Prop :=
  ∃ T : ContinuousMultilinearMap ℂ (fun v => (P v).V) R.V, T ≠ 0 ∧
    (∀ a, R.Fixed U (T a)) ∧ ∀ h a, R.π (i h) (T a) = T (fun v => (P v).π (h v) (a v))

end TestAction

namespace HeckeData.ProductAt

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {D : HeckeData F G} {τ : HeckeData.Symmetries F G} {S : Finset (Place F)}
  (B : D.ProductAt τ S)

/-- The subgroup specifying the finite levels off the displayed set. -/
def integralOff : Subgroup (AdelicGroupPoints F G) where
  carrier := {x | ∀ p ∉ finitePlacesIn S, atPlace F G (.inr p) x ∈ B.K p}
  one_mem' p _ := by rw [map_one]; exact (B.K p).one_mem
  mul_mem' hx hy p hp := by rw [map_mul]; exact (B.K p).mul_mem (hx p hp) (hy p hp)
  inv_mem' hx p hp := by rw [map_inv]; exact (B.K p).inv_mem (hx p hp)

/-- `outsideUnits` as a subgroup. -/
def unitSubgroup := awayKernel F G S ⊓ B.integralOff

end HeckeData.ProductAt

/-- Unitary irreducible local factors occurring in an irreducible unitary
representation with an outside spherical character have a total isometric
tensor realization on the outside fixed space. -/
def HeckeSphericalTensorStatement : Prop :=
  HeckeOutsideHaarStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {τ : HeckeData.Symmetries F G} {S : Finset (Place F)}
    (B : D.ProductAt τ S), D.X = ⊥ →
  ∀ {M : HaarData (AdelicGroupPoints F G)} {Q : Submodule ℂ (AdelicGroupPoints F G → ℂ)}
    (R : TestAction.{z} M Q) {H : S → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
    {N : ∀ v, HaarData (H v)} {L : ∀ v, Submodule ℂ (H v → ℂ)}
    (P : ∀ v, TestAction.{t} (N v) (L v))
    (e : (∀ v : S, PlaceGroupPoints F G v.val) ≃ₜ* (∀ v, H v)),
    let i := fun h => finiteSetInsertion F G S (e.symm h)
    IsTopologicallyIrreducible R.π → R.PreservesInner →
    (∀ v, IsTopologicallyIrreducible (P v).π) → (∀ v, (P v).PreservesInner) →
    (∃ c, HasSphericalCharacter R.algebraic B.unitSubgroup (awayKernel F G S) c ⊤) →
    R.OccursAt P B.outsideUnits i → Nonempty (R.PureTensors P B.outsideUnits i)

end Langlands.Stabilization.Global
