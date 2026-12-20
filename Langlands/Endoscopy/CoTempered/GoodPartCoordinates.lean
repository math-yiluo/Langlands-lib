import Langlands.Endoscopy.CoTempered.GoodPartValues

/-! # Parameter coordinates after passage to the good part -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u g r i o t v k

/-- The data on the Weil side before marking any of the three packet occurrences.
The GL block, field and measure are taken from `F`. -/
structure GoodPartCoordinates {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K} {y : Key K}
    (F : StarFactors.{u}) (base : V ≃ₜ* localWeilGroup F.F) (q : B.Presentation y) (z : Key K) where
  j : Fin q.t
  field : StarCoordinates F y.G base
  field₀ : StarCoordinates F q.residual.G base
  fieldτ : StarCoordinates F z.G base
  ψ₀ : ARep nonarchimedean (weilSubgroup F.F F.E) q.residual.G.degree
  φτ : LRep nonarchimedean (weilSubgroup F.F F.E) z.G.degree
  eτ : Option (B.P z).I
  ldim : B.C.lDim (q.gl j) = F.h.val * F.a.val
  adim : B.C.arthurDim (q.gl j) = F.b.val
  dim_eτ : ∀ l, eτ = some l → (B.P z).family.dim l = F.h.val * F.a.val
  gl : ∀ w d a, Matrix.trace ((B.block y.G y.field_eq (q.gl j)).val ((w,d),a)).val =
    Matrix.trace (F.gl.val ((field.move w,d),a)).val
  inducingParam : ∃ ψ, aClassOf ψ = q.residual.ψ.val ∧ ∀ w d a,
    Matrix.trace (ψ.val ((w,d),a)).val = Matrix.trace (ψ₀.val ((field₀.move w,d),a)).val
  residualParam : ∃ ψ, aClassOf ψ = z.ψ.val ∧ ∀ w d a,
    Matrix.trace (ψ.val ((w,d),a)).val = Matrix.trace (φτ.val (fieldτ.move w,d)).val
  oddGood : Odd F.b.val → B.C.goodType (B.P y).group (q.gl j) →
    ∃ l, eτ = some l ∧ ∀ w d a,
      Matrix.trace ((B.block z.G z.field_eq ((B.P z).block l)).val ((w,d),a)).val =
        Matrix.trace (F.δ.val (fieldτ.move w,d)).val
  oddOther : Odd F.b.val → ¬ B.C.goodType (B.P y).group (q.gl j) → eτ = none

/-- Construct the parameters, field identifications and the odd generator from
the retained block and the deletion on the tempered residual packet. -/
def GoodPartCoordinatesStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K} {p : B.Presentation x}
    {q : B.Presentation y} {D : StarData.{u,g,r,i,o}} (T : StarKeyData D B p),
      BlockTraceCatalog B → GoodPart p q → ∀ z : Key K, z.G.Tempered z.ψ →
      (Odd D.b → DeletesBad B T.τ z) → Nonempty (GoodPartCoordinates D.factors T.base q z)

end Langlands.Endoscopy.CoTempered
