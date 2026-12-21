import Langlands.Endoscopy.TransferFactor.AdelicTransfer
import Langlands.Endoscopy.TransferFactor.Global
import Langlands.Endoscopy.TransferFactor.RootProductStatement

/-! # Global matching of ordinary orbital integrals -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Global Langlands.Endoscopy.Data
open Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.TransferFactor.Global.Adelic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

universe u w

/-- Langlands–Shelstad §6.1. Match a product test with its transfer, including
the two convergent products of local class sums and their common value. -/
def MatchingStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G G₀ H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G₀.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType G₀.X.hom] [LocallyOfFiniteType H.X.hom]
    {W : Type u} [Group W] [TopologicalSpace W]
    {Wv : Places F → Type w} [∀ v, Group (Wv v)] [∀ v, TopologicalSpace (Wv v)]
    (p : LiftedTwist F G G₀) (E : TransferData F G₀ H W Wv) (γH : Lie.AffinePoints H F)
    {A B : PlaceTests F} {a : A.Source} {b : B.Target} (M : PlaceMatching a b)
    (S : Finset (Place F)) (arch : ∀ w, Sum.inl w ∈ S)
    (_goodG : a.GoodOutside S) (goodH : b.GoodOutside S)
    (f : ProductTest A S) (g : ∀ v ∈ S, (B v).Test)
    (c : Coordinates G A) (e : Coordinates H B) (m : Measures G) (n : Measures H)
    (q : ∀ v, (M.locus v).regular)
    (C : Classes G {δ | IsAdelicImage p E γH δ}
      (fun v => (M.classes v (q v)).reps) c.point)
    (D : Classes H {δ | ∀ v, geometricConjugate (Iso.refl ((B v).C (q v).val.1).G)
      (e.toLocal v (q v).val.1 (AdelicGroupPoints.atPlace F H v (diagonal F H γH)))
      (e.toLocal v (q v).val.1 (AdelicGroupPoints.atPlace F H v δ))}
      (fun v => ((b.atPlace v).R (q v).val.1 (q v).val.2).reps)
      (fun v j => e.point v ⟨(q v).val.1, j⟩))
    (Δ : ∀ v, PlaceGroupPoints F G v → ℂ),
  let t := adelicTransfer b goodH arch g
  let source := fun v j => (a.atPlace v).classical j (f.factor v)
  let target := fun v j =>
    (b.atPlace v).toOrbitalInputs.classical ⟨(q v).val.1, j⟩ (t.factor v)
  let weighted := fun v j => (M.factors v).full (q v) j * source v j
  let rhs := fun x : C.reps => deltaA p E γH x * m.phi (f.value c) x
  let lhs := fun y : D.reps => n.phi (t.value e) y
  (∀ v, (q v).val.2.val =
    e.toLocal v (q v).val.1 (AdelicGroupPoints.atPlace F H v (diagonal F H γH))) →
  (∀ v, ∀ hv : v ∈ S, M.LocalMatch v (f.factor v) (g v hv)) →
  M.FundamentalLemma S →
  (∀ δ, IsAdelicImage p E γH δ →
    HasFiniteProduct (fun v => Δ v (AdelicGroupPoints.atPlace F G v δ)) (deltaA p E γH δ)) →
  (∀ v δ (j : ↥((M.classes v (q v)).reps)), IsConj δ (c.point v j) →
    Δ v δ = (M.factors v).full (q v) j) →
  C.LocalGlobal → D.LocalGlobal →
  C.UnitSupport source → D.UnitSupport target →
  C.OrbitalProduct m (f.value c) source → D.OrbitalProduct n (t.value e) target →
  (∀ v, M.LocalMatch v (f.factor v) (t.factor v)) ∧
  M.family.Matches f.tensor t.tensor ∧
  rhs.HasFiniteSupport ∧ lhs.HasFiniteSupport ∧
  HasProd (fun v => ∑ j ∈ (M.classes v (q v)).reps, weighted v j) (∑ᶠ x, rhs x) ∧
  HasProd (fun v => (b.atPlace v).classical (q v).val (t.factor v)) (∑ᶠ y, lhs y) ∧
  (∑ᶠ y, lhs y) = ∑ᶠ x, rhs x

end Langlands.Endoscopy.TransferFactor.Global.Adelic
