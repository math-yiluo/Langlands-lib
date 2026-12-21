import Langlands.Stabilization.Coefficient.Geometry
import Langlands.Endoscopy.DualTorus
import Langlands.Endoscopy.DualRootDatum

/-! # The central intersection in the triplet count -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy Endoscopy.Data Endoscopy.Parameter Endoscopy.Nonstandard

variable {W : Type*} [Group W] [TopologicalSpace W] {L R : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {b : W → ComplexGL R.n}

/-- A common torus for the ambient and Levi data. The finite action records the
pinned Galois and twist actions on the dual torus. -/
structure TripletTorus (D : EndoscopicDatum L a) (E : EndoscopicDatum R b)
    (ι : ComplexGL R.n →* ComplexGL L.n) (X : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] where
  ρ : Γ →* basedAutomorphisms X.datum X.base
  γ : W →* Γ
  θ : Γ
  e : DualTorus X →* ComplexGL R.n
  injective : Function.Injective e
  continuous : letI := evaluationTopology X.Y; Continuous e
  torus_le : ∀ t, e t ∈ R.dual
  fixed_le : fixedG R ≤ e.range
  central : ∀ t, ι (e t) ∈ center L.toMatrixLGroup ↔ t ∈ dualCentre X
  ambient : ∀ y ∈ L.group, ∀ t ∈ dualCentre X,
    y.1 * ι (e t) * y.1⁻¹ = ι (e (dualAction X (ρ (γ y.2)).val t))
  levi : ∀ w, ∃ y ∈ R.group, y.2 = w ∧
    ∀ t, y.1 * e t * y.1⁻¹ = e (dualAction X (ρ (γ w)).val t)
  twisted : ∀ t, D.s * ι (e t) * D.s⁻¹ = ι (e (dualAction X (ρ θ).val t))
  twistedLevi : ∀ t, E.s * e t * E.s⁻¹ = e (dualAction X (ρ θ).val t)

/-- MW VI.6.5, p. 710. The intersection of the fixed Levi centre with the
ambient automorphisms is in the product of the endoscopic Levi dual group
and the fixed ambient centre. -/
def TripletCentreStatement : Prop :=
  ∀ {W : Type*} [Group W] [TopologicalSpace W] {L R : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {b : W → ComplexGL R.n}
    (D : EndoscopicDatum L a) (E : EndoscopicDatum R b)
    (ι : ComplexGL R.n →* ComplexGL L.n) {X : BasedDatum.{0,0,0}} {Γ : Type}
    [Group Γ] [Finite Γ] (_C : TripletTorus D E ι X Γ),
    let I := (fixedG R).map ι ⊓ D.aut
    (∀ x ∈ I, ∃ m ∈ E.dual, ∃ z ∈ fixedG L, x = ι m * z) ∧
    I ≤ E.dual.map ι ⊔ fixedG L

end Langlands.Stabilization.Descent
