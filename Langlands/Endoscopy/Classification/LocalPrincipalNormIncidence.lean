import Langlands.Endoscopy.Classification.LocalPrincipalIncidence
import Langlands.Endoscopy.SimultaneousTransfer.LeviChamber

/-! # Chamber incidence via the pinned torus of the norm chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer
open scoped PointInstances
universe u g r v

/-- A rational model of an ambient twisted group for comparing conjugacy classes. -/
structure OrbitModel (A : LocalGroup.{g}) (θ : MulAut A.X)
    {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} (α : G ≅ G) where
  e : A.X ≃* rationalPoints G
  action : ∀ x y, e ((TwistedSpace.ofAut θ).conj x y) = (rationalTwist α).conj (e x) (e y)

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- The two finite lists belong to the matching and stable classes of one
strongly regular target. This allows the source list to be empty. -/
def Row.OverNorm {A : LocalGroup.{g}} {B : LocalGroup.{r}} {θ : MulAut A.X}
    (R : Row A B θ) (N : NormData α (Iso.refl H))
    (e : OrbitModel A θ α) (f : OrbitModel B 1 (Iso.refl H)) (δ : rationalPoints H) : Prop :=
  N.Strong δ ∧ (∀ x ∈ R.source, N.Related δ (e.e x.point)) ∧
    ∀ y ∈ R.target, (rationalTwist (geometricTwist (Iso.refl H))).IsConjugate ⊤
      (baseChangeBasePoint (toAlgebraicClosure F) H δ)
      (baseChangeBasePoint (toAlgebraicClosure F) H (f.e y.point))

/-- Compare entry into the chambers only on the pinned tori. The target
must admit a strongly regular rational representative in its geometric class. -/
def NormChambers {I : Type v} (N : NormData α (Iso.refl H))
    (S : rationalPoints (geometricGroup G) → Prop)
    (T : I → rationalPoints (geometricGroup H) → Prop) : Prop :=
  ∀ t, let p := N.chart.sourceT t * N.chart.e
       let q := N.chart.targetT (N.chart.ξPoints t) * N.chart.e'
       ∀ δ : rationalPoints H, N.Strong δ →
         (rationalTwist (geometricTwist (Iso.refl H))).IsConjugate ⊤ q
           (baseChangeBasePoint (toAlgebraicClosure F) H δ) →
         (S p ↔ ∃ i, T i q)

/-- Rational incidence of an ambient row follows from geometric chambers,
separation of target labels and comparison on the pinned torus. -/
def NormIncidenceStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {I : Type v}
    {G H M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {β : M ≅ M} {U : I → GroupScheme (Spec (CommRingCat.of F))}
    [∀ i, IsAffine (U i).X.left] [∀ i, LocallyOfFiniteType (U i).X.hom]
    (N : NormData α (Iso.refl H)) (P : LeviCoordinates α β)
    (Q : ∀ i, LeviCoordinates (Iso.refl H) (Iso.refl (U i)))
    (S : Set (rationalPoints (geometricGroup M)))
    (T : ∀ i, Set (rationalPoints (geometricGroup (U i))))
    {A : LocalGroup.{g}} {B : LocalGroup.{r}} {θ : MulAut A.X} (R : Row A B θ)
    (e : OrbitModel A θ α) (f : OrbitModel B 1 (Iso.refl H)) (δ : rationalPoints H),
    R.OverNorm N e f δ → P.GeometricChamber S → (∀ i, (Q i).GeometricChamber (T i)) →
    (∀ i j q, (Q i).enters (T i) q → (Q j).enters (T j) q → i = j) →
    NormChambers N (P.enters S) (fun i => (Q i).enters (T i)) →
    R.Incidence (e.e ⁻¹' (P.chart.j '' LeviCoordinates.rationalPart S))
      (fun i => f.e ⁻¹' ((Q i).chart.j '' LeviCoordinates.rationalPart (T i)))

end Langlands.Endoscopy.Classification.PrincipalCuts
