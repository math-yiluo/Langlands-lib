import Langlands.GroupScheme.CocycleBaseChangeTriviality
import Langlands.GroupScheme.Rational.SimplyConnectedHasseAlmostSimple

/-! # The pointed set of everywhere locally trivial torsor classes

The absolute-cover cocycle model gives `ker¹(F, G)` for smooth affine groups.
The map on these pointed sets gives the fibre used in Kottwitz's coefficient
`c₂(γ₀)` (1990, §3), with `G` in the source taken to be the centralizer of `γ₀`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u

namespace Langlands.GroupScheme

variable (F : Type u) [Field F] [NumberField F]

local notation "S" => Spec (CommRingCat.of F)
local notation "U" => Over.mk (algebraBaseMap F (AlgebraicClosure F))

private def kernelSetoid (G : GroupScheme S) :
    Setoid {ξ : Cocycle G U // ξ.LocallyTrivial} :=
  (Cocycle.cohomologySetoid G U).comap Subtype.val

/-- Cohomology classes of actual cocycles on the algebraic-closure cover,
trivial on the pullback cover at every completion of the number field. -/
def NumberFieldHasseKernel (G : GroupScheme S) :=
  Quotient (kernelSetoid F G)

namespace NumberFieldHasseKernel

variable {F}
variable {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- The class of an everywhere locally trivial cocycle. -/
def mk (ξ : Cocycle G U) (hξ : ξ.LocallyTrivial) : NumberFieldHasseKernel F G :=
  Quotient.mk (kernelSetoid F G) ⟨ξ, hξ⟩

private theorem locallyTrivial_of_trivial {ξ : Cocycle G U} (hξ : ξ.IsTrivial) :
    ξ.LocallyTrivial := fun _ => hξ.baseChange _ _ _

omit [NumberField F] in
private theorem coboundary_trivial (f : U ⟶ G.X) : (Cocycle.coboundary f).IsTrivial :=
  ⟨f, fun _ _ => rfl⟩

/-- The base point of `ker¹(F, G)`, represented by the trivial torsor cocycle. -/
def trivial : NumberFieldHasseKernel F G :=
  mk (Cocycle.coboundary 1) (locallyTrivial_of_trivial (coboundary_trivial 1))

theorem mk_eq_trivial_iff (ξ : Cocycle G U) (hξ : ξ.LocallyTrivial) :
    mk ξ hξ = trivial ↔ ξ.IsTrivial := by
  constructor
  · intro h
    have hc : ξ.Cohomologous (Cocycle.coboundary 1) := Quotient.exact h
    obtain ⟨f, hf⟩ := hc.symm
    refine ⟨f⁻¹, fun a b => ?_⟩
    rw [hf]
    simp only [Cocycle.twist, Cocycle.coboundary, MonObj.comp_one, inv_one, mul_one,
      GrpObj.comp_inv, inv_inv]
  · intro h
    exact Quotient.sound (h.cohomologous (coboundary_trivial 1))

/-- The map on `ker¹` induced by a group-scheme homomorphism. -/
def map (f : G ⟶ H) : NumberFieldHasseKernel F G → NumberFieldHasseKernel F H :=
  Quotient.map (fun x => ⟨x.1.map f, Cocycle.LocallyTrivial.map x.2 f⟩)
    (fun _ _ h => Cocycle.Cohomologous.map h f)

theorem map_mk (f : G ⟶ H) (ξ : Cocycle G U) (hξ : ξ.LocallyTrivial) :
    map f (mk ξ hξ) = mk (ξ.map f) (hξ.map f) :=
  rfl

@[simp] theorem map_trivial (f : G ⟶ H) :
    map f (trivial (G := G)) = trivial := by
  rw [trivial, map_mk, mk_eq_trivial_iff]
  exact (coboundary_trivial 1).map f

/-- The inverse image of the distinguished point under the map on `ker¹`.
For `G = I₀` and `f : I₀ ⟶ H` the centralizer inclusion, its cardinality
is the factor `c₂(γ₀)` in the point count. -/
def Relative (f : G ⟶ H) :=
  {x : NumberFieldHasseKernel F G // map f x = trivial}

end NumberFieldHasseKernel

end Langlands.GroupScheme
