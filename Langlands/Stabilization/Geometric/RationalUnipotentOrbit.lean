import Langlands.Stabilization.Geometric.Descent.RationalOrbit
import Langlands.Stabilization.Geometric.Descent.CentralTranslation
import Langlands.Stabilization.Geometric.Descent.CentralUnits

/-! # Rational representatives of unipotent orbital labels -/

noncomputable section

open Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

open Descent

/-- In the unipotent fibre, a rational representative has a unique central
unit whose removal leaves it unipotent. The rational translation stabilizer
is trivial. Normalization preserves the outside test and recovers the full
set of unipotent local lifts by conjugation in the height domain. -/
def RationalUnipotentOrbitStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} (D : DistributionBasis ζ S T) (a : RationalOrbit ζ S)
    (K : Levels (G.component a.i).G), HyperspecialOutside S K →
    let E := rationalPoints.map (Z.embed a.i)
    let U := centralUnits S (Z.embed a.i) K
    let j := G.indices S a.i
    let unip := fun x : G.ComponentPoints S j =>
      ∀ v : S, ((G.localGroup v.val).component (j v)).Unipotent (x v)
    (D.orbital a.orbitalClass ∈ D.Γunip ↔
      ∃! z : U, (G.component a.i).Unipotent ((E z.val)⁻¹ * a.x)) ∧
    (D.orbital a.orbitalClass ∈ D.Γunip → classStabilizer (Z.central a.i) a.x = ⊥) ∧
    ∀ z : rationalPoints Z.Z.toGrp, (G.component a.i).Unipotent ((E z)⁻¹ * a.x) →
      let u := (E z)⁻¹ * a.x
      E z = a.s ∧ z ∈ U ∧
      (∀ g, ConjugatesOutside S K a.x g ↔ ConjugatesOutside S K u g) ∧
      G.rationalAt S a.i u ∈ Z.domain S j ∧ unip (G.rationalAt S a.i u) ∧
      ∀ y : G.ComponentPoints S j, unip y →
        ((⟨j, y⟩ : G.Points S) ∈ a.orbitalClass.val ↔
          ∃ h : Z.domain S j, y = MulAut.conj h.val (G.rationalAt S a.i u))

end Langlands.Stabilization.Geometric
