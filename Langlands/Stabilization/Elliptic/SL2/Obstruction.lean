import Langlands.Stabilization.Elliptic.SL2.Realization
import Langlands.Stabilization.Elliptic.GlobalObstruction

/-! # The cohomological obstruction for SL₂ in determinant coordinates -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory Endoscopy.EllipticSL2
open scoped CategoryTheory.MonObj

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {d : F} [Fact (¬ IsSquare d)]

/-- Use the split group itself with the identity inner twisting. -/
def TorusModel.datum (m : TorusModel d) (z : Torus d) : RegularDatum F (group F) where
  G₀ := group F
  a := m.choice
  γ₀ := m.point z
  ψ := { toFun := fun _ => MulEquiv.refl _, naturality := by intros; rfl }
  D := group F
  d := 𝟙 _

/-- Identify the two descriptions of the same geometric fibre. -/
def relabel {b b' : GeometricClass F (group F)} (h : b = b') :
    AdelicClasses F (group F) b ≃ AdelicClasses F (group F) b' :=
  Equiv.cast (congrArg (AdelicClasses F (group F)) h)

/-- The obstruction graph is total and takes both character values. At the
nontrivial fixed point the value is the quadratic Artin sign of the determinant. -/
def ObstructionStatement : Prop :=
  GlobalTorusTateNakayamaStatement →
  ∀ (F : Type) [Field F] [NumberField F] (d : F) [Fact (¬ IsSquare d)]
    (z : Torus d), z.val.val.im ≠ 0 →
    Nonempty (TorusModel d) ∧ Nonempty (Labels z) ∧
    ∀ (m : TorusModel d) (L : Labels z),
      let r := m.datum z
      r.IsRegularElliptic ∧ r.geometricClass = geometric z ∧
      Nat.card (kottwitzGroup r.a) = 2 ∧
      (∃! κ : kottwitzGroup r.a, κ ≠ 1) ∧
      (∀ χ : kottwitzGroup r.a →* ℂˣ, ∃ a, r.HasObstruction a χ) ∧
      ∀ (h : r.geometricClass = geometric z) (a : AdelicClasses F (group F) r.geometricClass),
        (∃! χ, r.HasObstruction a χ) ∧
        ∀ χ, r.HasObstruction a χ →
          (χ = 1 ↔ ∃! c, localize F (group F) r.geometricClass c = a) ∧
          ∀ κ : kottwitzGroup r.a, κ ≠ 1 →
            (χ κ : ℂ) = sign d (L.adelic (relabel h a))

end Langlands.Stabilization.Elliptic.SL2
