import Langlands.Endoscopy.Weighted.NonstandardCentralizers

/-! # Levi root sets over a fixed centre -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {D : BasedDatum.{0,0,0}} {I : Type}

/-- The roots of the centralizer of a real space in dual torus coordinates. -/
def zeroRoots (D : BasedDatum.{0,0,0}) (a : E →ₗ[ℝ] DualDirections D)
    (b : I → D.Y) (U : Submodule ℝ E) : Set I :=
  {i | ∀ x ∈ U, a x (b i) = 0}

/-- All centralizer root sets over `R`, with equal sets identified. The map `b`
can include the change from a simply connected cover to ambient coordinates. -/
def RelativeLeviRoots (D : BasedDatum.{0,0,0}) (a : E →ₗ[ℝ] DualDirections D)
    (b : I → D.Y) (R : Submodule ℝ E) :=
  {J : Set I // ∃ U ≤ R, J = zeroRoots D a b U}

namespace RelativeLeviRoots
variable {a : E →ₗ[ℝ] DualDirections D} {b : I → D.Y} {R : Submodule ℝ E}

def roots (L : RelativeLeviRoots D a b R) := L.val

def space (L : RelativeLeviRoots D a b R) : Submodule ℝ E :=
  cutByCoroots D a R (b '' L.roots)

def centralizer (D : BasedDatum.{0,0,0}) (a : E →ₗ[ℝ] DualDirections D)
    (b : I → D.Y) (R U : Submodule ℝ E) : RelativeLeviRoots D a b R :=
  ⟨zeroRoots D a b (U ⊓ R), U ⊓ R, inf_le_right, rfl⟩

end RelativeLeviRoots

/-- A set of roots cut out by an algebraic subtorus of the fixed centre `Z`. -/
def IsSubtorusCentralizer (D : BasedDatum.{0,0,0}) (Z : Subgroup (DualTorus D))
    (b : I → D.Y) (J : Set I) : Prop :=
  ∃ S : Subgroup (DualTorus D), S ≤ Z ∧ IsTorusKernel D S ∧ dualNeutral D S = S ∧
    J = {i | ∀ t ∈ S, t (.ofAdd (b i)) = 1}

/-- Completeness and uniqueness of the real description of relative Levis. -/
def RelativeLeviRootsStatement (D : BasedDatum.{0,0,0}) (I : Type) [Finite I]
    (E : Type u) [AddCommGroup E] [Module ℝ E] : Prop :=
  ∀ (a : E →ₗ[ℝ] DualDirections D) (b : I → D.Y) (R : Submodule ℝ E),
    Finite (RelativeLeviRoots D a b R) ∧
    Function.Injective (fun L : RelativeLeviRoots D a b R => L.space) ∧
    (∀ L : RelativeLeviRoots D a b R, L.space ≤ R ∧ L.roots = zeroRoots D a b L.space) ∧
    (∀ U ≤ R, (RelativeLeviRoots.centralizer D a b R U).roots = zeroRoots D a b U) ∧
    ∀ Z : Subgroup (DualTorus D), IsTorusKernel D Z → R.map a = torusDirections D Z →
      ∀ J : Set I, (∃ L : RelativeLeviRoots D a b R, L.roots = J) ↔
        IsSubtorusCentralizer D Z b J

end Langlands.Endoscopy.Weighted
