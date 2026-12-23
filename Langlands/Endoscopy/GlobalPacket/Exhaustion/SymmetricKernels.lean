import Langlands.Endoscopy.GlobalPacket.Exhaustion.HeckeKernels
import Langlands.Stabilization.Global.RestrictedHecke

/-! # Kernels invariant under independent local involutions -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Global

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

/-- Apply the prescribed automorphism at just one place. -/
def changePlace (σ : HeckeData.Symmetries F G) (v : Place F)
    (x : AdelicGroupPoints F G) : AdelicGroupPoints F G :=
  ofPlace F G v (σ v (atPlace F G v x)) * (HeckeData.awayPart v x).val

/-- Compatibility with the local involutions on functions and with the omitted units. -/
structure LocalInvolutions (D : HeckeData F G) (σ : HeckeData.Symmetries F G)
    (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))) : Prop where
  involutive : ∀ v, Function.Involutive (σ v)
  preserves : ∀ v, ∀ f ∈ D.space, f ∘ changePlace σ v ∈ D.space
  unramified : ∃ S : Finset (FinitePlace F),
    ∀ p ∉ S, ∀ x ∈ L p, σ (.inr p) x ∈ L p

/-- The full locally symmetric module at cofinal levels still approximates local
probability kernels. Each generating change of place preserves Haar measure. -/
def SymmetricKernelsStatement : Prop :=
  HeckeLevelsStatement → HeckeKernelsStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {d : ℕ}, SmoothOfRelativeDimension d G.X.hom →
    ∀ D : HeckeData F G, D.X = ⊥ → D.θ = .refl _ →
    ∀ (σ : HeckeData.Symmetries F G)
      (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))),
    D.CompatibleLevels L → HeckeData.Covers L → LocalInvolutions D σ L →
    (∀ v, MeasurePreserving (changePlace σ v) Measure.haar Measure.haar ∧
      Function.Involutive (changePlace σ v) ∧
      ∀ x y, changePlace σ v (x * y) = changePlace σ v x * changePlace σ v y) ∧
    (∀ f, f ∈ D.symmetric σ ↔ f ∈ D.space ∧ ∀ v, f ∘ changePlace σ v = f) ∧
    ApproximatesLocalKernels Measure.haar (fun j : LevelTest D σ L => j.1) (fun j => j.2.val)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
