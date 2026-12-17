import Langlands.Ngo.Counting.SchemeCocycle

/-! # Characters of the component group and continuous cohomology -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.ProfiniteCohomology

universe u v

/-- An invariant component character inducing the given character of continuous
cohomology by evaluation of cocycles at geometric Frobenius. -/
def IsComponentLift (k : Type u) [Field k] [Finite k]
    (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom]
    [IsSmoothRep (pointModule k G)] {D : Type v} [CommGroup D]
    (κ : pointH1 k G →* D) (χ : componentGroup k G →* D) : Prop :=
  let c := componentProjection k G
  let σ := geometricFrobeniusOnPoints k G.toGrp
  let frob := FiniteField.geometricFrobenius k (AlgebraicClosure k)
  (∀ p, χ (c (σ p)) = χ (c p)) ∧
    ∀ z : pointCocycles k G, χ (c (cocycleValue k G z frob)) = κ (pointClass k G z)

/-- For finitely generated components the torsor characters have finite-order
lifts. In finite type the lift is unique. -/
def PointCharacterStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] [Group.FG (componentGroup k G)],
    ∃ hs : IsSmoothRep (pointModule k G),
      letI := hs
      Finite (pointH1 k G) ∧
      ∀ (D : Type v) [CommGroup D],
        (∀ κ : pointH1 k G →* D,
          (∃ χ : componentGroup k G →* D, IsComponentLift k G κ χ ∧
            IsOfFinOrder χ ∧ Finite χ.range) ∧
          (QuasiCompact G.X.hom → ∃! χ : componentGroup k G →* D, IsComponentLift k G κ χ)) ∧
        ∀ χ : componentGroup k G →* D,
          (∀ p, χ (componentProjection k G (geometricFrobeniusOnPoints k G.toGrp p)) =
            χ (componentProjection k G p)) →
          ∃! κ : pointH1 k G →* D, IsComponentLift k G κ χ

end Langlands.Ngo.Counting
