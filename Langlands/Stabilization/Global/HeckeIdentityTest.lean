import Langlands.Stabilization.Global.HeckeAssembly
import Langlands.GroupScheme.Reductive.Basic

/-! # A test equal to one at the identity in the twisted chart -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.Global

/-- A compactly supported Hecke test at any prescribed smaller open level,
with trivial compact type on both sides at infinity. -/
def HeckeIdentityTestStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G), IsConnectedReductive G → D.X = ⊥ → D.SeparatedInfinity →
    ∀ U : OpenSubgroup (FiniteAdelicGroupPoints F G), U ≤ D.Kf →
    ∃ f : D.symmetric (fun _ => .refl _), f.val 1 = 1 ∧ HasCompactSupport f.val ∧
      (∀ (k : D.K) (x : AdelicGroupPoints F G),
        f.val ((ofInfinite F G k.val)⁻¹ * x) = f.val x ∧
        f.val (x * D.θ (ofInfinite F G k.val)) = f.val x) ∧
      ∀ a b, f.val (pair F G a b) = if b ∈ U then f.val (ofInfinite F G a) else 0

end Langlands.Stabilization.Global
