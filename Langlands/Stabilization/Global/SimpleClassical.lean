import Langlands.Stabilization.Global.SimpleOrbit
import Langlands.Stabilization.Global.SimpleRational

/-! # Signed block criteria for the simple classical coordinates -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands Langlands.Endoscopy Langlands.Endoscopy.ClassicalTits
open Langlands.Endoscopy.Tempered Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.EvenOrthogonal (Cuts StandardFlag)
open Langlands.Endoscopy.EvenOrthogonal.MatrixModel.Comparison (specialEquiv)
open Langlands.Endoscopy.SplitBC (Family)
open Langlands.Endoscopy.SplitBC.LeviBlocks (leviEquiv)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
  Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
  Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Global
universe u w
namespace SimpleClassical

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- A change of signed block coordinates on a split group. -/
inductive SplitStep (k : Family) (n : ℕ) :
    SplitBC.points k n F.Carrier → SplitBC.points k n F.Carrier → Prop where
  | blocks (c d : Cuts n) (B : BlockMap c d) (h : c.last = d.last)
      (x : c.Blocks F.Carrier) (y : SplitBC.points k (n-c.last) F.Carrier) :
      SplitStep k n (leviEquiv c (x,y)).val (leviEquiv d
        (B.act (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul 1) x,
        cast (congrArg (fun i => ↥(SplitBC.points k (n-i) F.Carrier)) h) y)).val

/-- Unitary block changes use the involution of the quadratic extension. -/
inductive UnitaryStep (E : PadicField.{u} p) [Algebra F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] (b : Family) (n : ℕ)
    (φ : ∀ c : Cuts n, Unitary.Chart F E b c) :
    QuasiSplitUnitary.points F E b n → QuasiSplitUnitary.points F E b n → Prop where
  | blocks (c d : Cuts n) (B : BlockMap c d) (h : c.last = d.last) (x y) :
      UnitaryStep E b n φ (φ c (x,y)).val (φ d
        (B.act (QuasiSplitUnitary.conjugation F E) (QuasiSplitUnitary.conjugation_sq F E) x,
        cast (congrArg (fun i => ↥(QuasiSplitUnitary.points F E b (n-i))) h) y)).val

/-- Changes of chart on even special orthogonal groups, with either
residual sign on block charts and independent roots on wing charts. -/
inductive EvenStep (m : ℕ) (δ : F.Carrierˣ) :
    EvenOrthogonal.MatrixModel.points m δ → EvenOrthogonal.MatrixModel.points m δ → Prop where
  | blocks (s t : StandardFlag m δ) (hs : s.wing = none ∨ s.cuts.last = m)
      (ht : t.wing = none ∨ t.cuts.last = m)
      (es) (hes : IsEvenBlockChart F s es) (et) (het : IsEvenBlockChart F t et)
      (B : BlockMap s.cuts t.cuts) (z : ZMod 2) (h : s.cuts.last = t.cuts.last)
      (x : s.cuts.Blocks F.Carrier) (y : EvenOrthogonal.special (m-s.cuts.last) δ) :
      EvenStep m δ (es (x,specialEquiv _ δ y)).val
        (et (B.act (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul 1) x,
          specialEquiv _ δ (cast (congrArg (fun i => ↥(EvenOrthogonal.special (m-i) δ)) h)
            (evenResidualAction z y)))).val
  | wings (c d : Cuts m) (w w' : {w : F.Carrier // w ^ 2 = δ.val})
      (es) (hes : IsEvenWingChart F c w es) (et) (het : IsEvenWingChart F d w' et)
      (B : BlockMap c.finish d.finish) (x) :
      EvenStep m δ (es x).val (et (B.act (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul 1) x)).val

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] (Z : LocalFamily.{u,w} k) (e : Z.Ell)

/-- The actual Levi charts of repeated occurrences and the actions of pair
symmetries are identified by signed block changes. -/
structure Charts {M : Type u} [Group M] (i : rationalPoints (Z.upper e).H ≃* M)
    (R : M → M → Prop) : Prop where
  ordinary : ∀ x, rationalPoints.map (Z.upper e).θ.hom x = x
  central : ∀ z, (Z.upper e).S.χ z = 1
  top : (Z.upper e).RegularProjection
  identity : ∃ c ∈ (Z.sym (Z.top e)).members, c.Unweighted ∧ ∀ x, c.I.map x = x
  relevant : IsEmpty (Z.Irrelevant e)
  lower : ∀ s, (Z.Y (Z.pair e s)).RegularProjection
  repeated : ∀ s t (h : Z.pair e s = Z.pair e t) x,
    Relation.EqvGen R (i ((Z.targetLevi e t).W.down.chart.j x))
      (i ((Z.atPair e s (Z.pair e t) h).W.down.chart.j x))
  action : ∀ s, ∀ c ∈ (Z.sym (Z.pair e s)).members, c.Unweighted ∧ ∀ x,
    Relation.EqvGen R (i ((Z.targetLevi e s).W.down.chart.j x))
      (i ((Z.targetLevi e s).W.down.chart.j (c.I.map x)))

/-- A top symmetry induces the reflection in the last axis. -/
def Reflection (m : ℕ) (δ : F.Carrierˣ)
    (i : rationalPoints (Z.upper e).H ≃* EvenOrthogonal.MatrixModel.points m δ) : Prop :=
  ∃ c ∈ (Z.sym (Z.top e)).members, c.Unweighted ∧ ∀ x,
    (i (c.I.map x)).val.val * Even.epsilonMatrix m = Even.epsilonMatrix m * (i x).val.val

end SimpleClassical
open SimpleClassical

/-- Signed block identifications imply the regular-locus criteria for the
simple projection of local transfer. -/
def SimpleClassicalStatement : Prop :=
  SimpleOrbitStatement.{u,u} → SimpleRationalStatement.{u,u,w} →
  ∀ {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (Z : LocalFamily.{u,w} k) (e : Z.Ell)
    {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
    (∀ (b : Family) (n : ℕ) (i : rationalPoints (Z.upper e).H ≃* SplitBC.points b n F.Carrier),
      Charts Z e i (SplitStep F b n) → Z.SimpleGeometry e) ∧
    (∀ (E : PadicField.{u} p) [Algebra F.Carrier E.Carrier]
      [Algebra.IsQuadraticExtension F.Carrier E.Carrier] (b : Family) (n : ℕ),
      ∃ φ : ∀ c : Cuts n, Unitary.Chart F E b c, (∀ c, Unitary.Reads F E b (φ c)) ∧
      ∀ i : rationalPoints (Z.upper e).H ≃* QuasiSplitUnitary.points F E b n,
        Charts Z e i (UnitaryStep F E b n φ) → Z.SimpleGeometry e) ∧
    ∀ (m : ℕ) (δ : F.Carrierˣ)
      (i : rationalPoints (Z.upper e).H ≃* EvenOrthogonal.MatrixModel.points m δ),
      Charts Z e i (EvenStep F m δ) → Reflection F Z e m δ i → Z.SimpleGeometry e

end Langlands.Stabilization.Global
