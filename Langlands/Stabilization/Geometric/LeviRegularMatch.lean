import Langlands.Stabilization.Geometric.LeviOrbitSeparation
import Langlands.Stabilization.Geometric.LeviOrbitalScale
import Langlands.Stabilization.Geometric.StronglyRegularRadical

/-! # Matching a stable Levi class from a single regular image -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

universe u v w r
namespace Langlands.Stabilization.Geometric
open LeviInduction LeviInduction.Integration

/-- A lift on a specified global component of the Levi. -/
def LeviInduction.LiftAt {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} (I : LeviInduction A)
    (b : I.M.ζ.OrbitalClass I.M.V) (i : I.M.G.Index) (x : I.sourceAt i) : Prop :=
  (⟨I.M.G.indices I.M.V i,x.val⟩ : I.M.G.Points I.M.V) ∈ b.val

/-- A lift of one member has image in the specified ambient stable class. -/
def LeviInduction.MeetsAmbient {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} (I : LeviInduction A)
    (δ : I.M.ζ.RegularStableClass I.M.V) (ε : A.ζ.RegularStableClass A.V) : Prop :=
  ∃ (b : ↥δ.orbits) (i : I.M.G.Index) (x : I.sourceAt i), I.LiftAt b.val i x ∧
    ∃ d : ↥ε.orbits, (⟨A.G.indices A.V (I.embedding.index i),
      (inclusion i x).val.val⟩ : A.G.Points A.V) ∈ d.val.val

/-- The entire radical translate lies in a single conjugacy orbit. For
all choices of Levi lifts the match is characterized by ordinary conjugacy
in the target height subgroup and the indicated target orbital class. -/
def LeviRegularMatchStatement : Prop :=
  LeviStableImageStatement.{u} → LeviRegularConjugacyStatement.{u} →
  LeviOrbitSeparationStatement.{u} → RationalRadicalConjugationStatement.{u} →
  StronglyRegularRadicalStatement.{u} → UnipotentRadicalCellsStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration)
    (δ : I.M.ζ.RegularStableClass I.M.V) (ε : A.ζ.RegularStableClass A.V),
    I.MeetsAmbient δ ε →
    (∀ b : ↥δ.orbits, ∃ i x, I.LiftAt b.val i x) ∧
    ∃! φ : ↥δ.orbits ↪ ↥ε.orbits, ∀ (b : ↥δ.orbits) (i : I.M.G.Index) (x : I.sourceAt i),
      I.LiftAt b.val i x →
      (∀ u : (D.R i).radicalGroup A.Z A.V,
        IsConj (inclusion i x).val ((inclusion i x).val * u.val)) ∧
      ∀ (d : A.ζ.OrbitalClass A.V) (y : I.targetAt i),
        D.OrbitMatch b.val d i x y ↔ d = (φ b).val ∧ IsConj (inclusion i x).val y

end Langlands.Stabilization.Geometric
