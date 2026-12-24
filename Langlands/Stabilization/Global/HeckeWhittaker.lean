import Langlands.Endoscopy.TransferFactor.GlobalTwistedStatement
import Langlands.Endoscopy.TransferFactor.GlobalWhittaker

/-! # The global Whittaker multiplier and the twisted product formula -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.HarmonicAnalysis
open Langlands.Endoscopy.TransferFactor Langlands.Endoscopy.TransferFactor.Global
open Langlands.Endoscopy.TwistedTransferFactor

namespace Langlands.Stabilization.Global

universe u w

namespace HeckeWhittaker

variable (F : Type) [Field F] [NumberField F]

abbrev Torus := CommGroupScheme (Spec (CommRingCat.of F))

def Geometric (T : Torus F) : Prop :=
  IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj T).toGrp

abbrev Characters (T : Torus F) := splitCharacters F (AlgebraicClosure F) T

/-- The rational tori of the two splittings and a torus realizing the
fixed source characters, with their Galois action. -/
structure Data where
  source : Torus F
  fixed : Torus F
  target : Torus F
  src : Geometric F source
  pos : Geometric F fixed
  neg : Geometric F target
  θ : Characters F source ≃ₗ[ℤ] Characters F source
  pull : Characters F fixed →ₗ[ℤ] Characters F source
  injective : Function.Injective pull
  image : ∀ x, (∃ y, pull y = x) ↔ θ x = x
  equivariant : ∀ σ y, pull (characterLattice.galoisRepresentation F (AlgebraicClosure F)
    fixed σ y) = characterLattice.galoisRepresentation F (AlgebraicClosure F) source σ (pull y)
  rank : Module.finrank ℤ (Characters F fixed) = Module.finrank ℤ (Characters F target)
  ψ : UnitaryAdditiveCharacter (Adeles F)
  rational : ∀ x : F, ψ (Langlands.Global.diagonal F x) = 1

variable {F}

/-- Root number of the difference of the two complexified lattices. -/
def Data.epsilon (d : Data F) (ε : TorusRootNumbers F) (v : Places F) : ℂˣ :=
  ε d.fixed d.ψ v / ε d.target d.ψ v

variable {X : Type u} (L : Twisted.Family.{u,w} F X) {W : Type} [Group W]

/-- The value of the splitting-normalized factor at the global norm,
including the absolute third term and the discriminant. -/
def baseValue (a : Twisted.Reference L W) (n : Convention)
    (c : Places F → ℂˣ) (v : Places F) : ℂˣ :=
  n.product ⟨(L.values v).I, (L.values v).II, fun _ => c v⟩ a.x * (L.values v).IV a.x

/-- A local absolute family specified by its relative factors and the
formula on a single reference pair, with the third term localized from
the global obstruction. -/
structure Splitting (a : Twisted.Reference L W) (n : Convention)
    (Δ : Places F → X → ℂˣ) where
  absolute : L.Absolute n Δ
  third : Places F → ℂˣ
  lift : Twisted.Lift a.obs third
  compatible : lift.loc.Compatible
  base : ∀ v, Δ v a.x = baseValue L a n third v

end HeckeWhittaker

open HeckeWhittaker

/-- The virtual root number is one globally. Switching from a common
splitting to a common Whittaker normalization preserves the adelic factor. -/
def HeckeWhittakerStatement : Prop :=
  Twisted.ProductStatement.{u,w} →
  ∀ {F : Type} [Field F] [NumberField F]
    (d : HeckeWhittaker.Data F) (ε : TorusRootNumbers F), HasArtinProduct ε →
    HasFiniteProduct (d.epsilon ε) 1 ∧
    ∀ {W : Type} [Group W] {X : Type u} (L : Twisted.Family.{u,w} F X)
      (a b : Twisted.Reference L W) (r : Twisted.Relative L a b),
      a.splitLift.loc.Compatible → b.splitLift.loc.Compatible → r.lift.loc.Compatible →
      ∀ (n : Convention) (Δ : Places F → X → ℂˣ), Splitting L a n Δ →
      let Δψ := fun v x => d.epsilon ε v * Δ v x
      L.Absolute n Δψ ∧
      HasFiniteProduct (fun v => Δψ v a.x) (a.weight L n) ∧
      ∀ x, (L.ratio n x a.x).HasFiniteMulSupport →
        Twisted.deltaA L n a x = Twisted.deltaA L n b x ∧
        HasFiniteProduct (fun v => Δ v x) (Twisted.deltaA L n a x) ∧
        HasFiniteProduct (fun v => Δψ v x) (Twisted.deltaA L n a x)

end Langlands.Stabilization.Global
