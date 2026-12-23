import Langlands.Stabilization.Descent.RationalSplitting
import Langlands.Stabilization.Descent.EndoscopicClasses
import Langlands.Stabilization.Coefficient.Global
import Langlands.GroupScheme.Lie.DimensionInduction
import Langlands.Endoscopy.Global.EllipticData
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent
import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary
import Langlands.Endoscopy.Weighted.OrbitalGerm

/-! # The recursive distributions of MW VI.5.2 and VI.5.4 in orbital coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global GroupScheme StableCorrespondence
open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Endoscopy.SimultaneousTransfer
open Endoscopy.Weighted.OrbitalGerm

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- A particular hyperspecial space, with the pinning condition of MW VI.1.1. -/
def Level (A : Space F) (v : FinitePlace F) : Type :=
  let k := Geometric.AtPlace F (.inr v)
  let B := atCompletion A (.inr v)
  letI : ValuativeRel k := FiniteCompletion.valuativeRel v
  letI : IsNonarchimedeanLocalField k := FiniteCompletion.isNonarchimedeanLocalField v
  letI := B.reductive.isAffineHom
  letI := isAffine_of_isAffineHom B.group.X.hom
  letI := Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology k B.group.X
  {U : Endoscopy.Weighted.TwistedUnit (rationalTwist B.twist) //
    ∃ M : Conventions.PinnedLevel B.group, U.K = M.model.integralPoints ∧
      M.correctable (B.twist ≪≫ B.group.innerIso U.origin)}

/-- Localizations, dual data and the chosen component of the global group. -/
structure Triplet (F : Type) [Field F] [NumberField F] where
  base : Endoscopy.Global.Setting F
  component : base.G.Index
  twist : (base.G.component component).G ≅ (base.G.component component).G
  outerOrder : FiniteGeometricOuterOrder twist
  dualTwist : ComplexGL base.L.n
  normalizes : ∀ x ∈ base.L.group, (dualTwist, (1 : base.W)) * x * (dualTwist, (1 : base.W))⁻¹ ∈
    base.L.group
  inverse_normalizes : ∀ x ∈ base.L.group,
    (dualTwist, (1 : base.W))⁻¹ * x * (dualTwist, (1 : base.W)) ∈ base.L.group
  a : base.W → ComplexGL base.L.n
  cocycle : IsCocycle base.L a

namespace Triplet

variable (X : Triplet F)

abbrev group := X.base.G.component X.component

def space : Space F := ⟨X.group.G, X.group.reductive, X.twist⟩

def L : TwistedMatrixLGroup X.base.W :=
  ⟨X.base.L, X.dualTwist, X.normalizes, X.inverse_normalizes⟩

abbrev Datum := GlobalEndoscopicDatum X.L X.a X.base.localization

/-- The class of the cocycle is taken modulo the kernel of localization. -/
def QuasiSplitInner : Prop :=
  IsQuasiSplit X.group.G ∧ GeometricallyInner X.twist ∧
  ∀ v, Cohomologous (X.base.L.weilPullback (X.base.localization v).toMonoidHom)
    (X.a ∘ X.base.localization v) 1

/-- The dimension of the simply connected cover of the derived group. -/
def dimSC : ℕ :=
  letI := X.group.cover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  GroupScheme.Lie.dimension X.group.sc

/-- In a presentation with inertia embedded as `(1,w)` off the bad places. -/
def UnramifiedOutside (D : X.Datum) (V : Finset (Place F)) : Prop :=
  ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V →
    ∀ w ∈ X.base.weilInertia v, (1, w) ∈ (D.localize (.inr v)).group

end Triplet

/-- Coefficients of the invariant distribution on rational classes, and the
stable orbital sums in the chosen measure and auxiliary test coordinates. -/
structure Input (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) where
  X : Triplet F
  arch : ∀ v : InfinitePlace F, (Sum.inl v : Place F) ∈ V
  levels : ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → Level X.space v
  ordinary : Tests.{0,0}
  stableIndex : Type
  stableRows : stableIndex → ordinary.Index →₀ ℂ
  coeff : ↥(Set.range (rationalOrbit (A := X.space) (V := V))) → Dist ordinary
  finite : ∀ O : Classes X.space V, (rationalClasses O).Finite
  relevant : X.Datum → Prop

namespace Input

variable (A : Input F V)

abbrev Class := Classes A.X.space V

/-- Add the VI.2.7 or VI.2.8 coefficients once per rational class. -/
def invariant (O : A.Class) : Dist A.ordinary :=
  letI := (A.finite O).fintype
  ∑ C : ↥(rationalClasses O), A.coeff ⟨C.val, Set.image_subset_range _ _ C.property⟩

/-- The stable orbital forms on the invariant quotient. -/
def stable : Tests.{0,0} where
  Test := A.ordinary.Q
  haar := A.ordinary.haar
  Index := A.stableIndex
  orbital i := Finsupp.linearCombination ℂ A.ordinary.eval (A.stableRows i)

def IsStable (d : Dist A.ordinary) : Prop := A.stable.kernel ≤ LinearMap.ker d

/-- Linear representatives in the invariant quotient for stable test classes. -/
abbrev Lift := {s : A.stable.Q →ₗ[ℂ] A.ordinary.Q // A.stable.classOf.comp s = LinearMap.id}

def lift : A.Lift :=
  let h := A.stable.classOf.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr A.stable.kernel.mkQ_surjective)
  ⟨h.choose, h.choose_spec⟩

/-- The maximal datum is dealt with separately for a quasi-split inner triplet. -/
def Included (D : A.X.Datum) : Prop :=
  A.relevant D ∧ D.datum.IsElliptic ∧ A.X.UnramifiedOutside D V ∧
    (A.X.QuasiSplitInner → D.datum.dual ≠ A.X.L.dual)

end Input

/-- Realization of a twisted datum with one choice of auxiliary coordinates
for the stable tests. The Galois dual model identifies the target group. -/
structure Term (A B : Input F V) (D : A.X.Datum) where
  globalData : Coefficient.GlobalData F D.datum
  projection : globalData.projection = A.X.base.projection.toMonoidHom
  galoisGroup : Subgroup (ComplexGL A.X.L.n × Field.absoluteGaloisGroup F)
  connected : _root_.IsConnected
    ((fun g : ComplexGL A.X.L.n => (g, (1 : Field.absoluteGaloisGroup F))) ⁻¹'
      (galoisGroup : Set (ComplexGL A.X.L.n × Field.absoluteGaloisGroup F)))
  dual_eq : (⟨A.X.L.n, galoisGroup, connected⟩ : MatrixLGroup _).dual = D.datum.dual
  outer : ∀ x : ComplexGL A.X.L.n × A.X.base.W, x ∈ D.datum.group →
    ∃ g : ComplexGL A.X.L.n, (g, A.X.base.projection x.2) ∈ galoisGroup ∧
    ∃ h ∈ D.datum.dual, ∀ y ∈ D.datum.dual,
      x.1 * y * x.1⁻¹ = (g * h) * y * (g * h)⁻¹
  realizes : Elliptic.DualModel F B.X.group.G ⟨A.X.L.n, galoisGroup, connected⟩
  localModel : ∀ v, Elliptic.DualModel (Geometric.AtPlace F v)
    ((GroupScheme.baseChange (algebraBaseMap F (Geometric.AtPlace F v))).obj B.X.group.G)
    ((⟨A.X.L.n, galoisGroup, connected⟩ : MatrixLGroup _).weilPullback
      (A.X.base.G.localization v).closure.res.toMonoidHom)
  inner : B.X.QuasiSplitInner
  smaller : A.X.QuasiSplitInner → B.X.dimSC < A.X.dimSC
  charts : Charts A.X.space B.X.space V
  finite : ∀ O, (endoscopicClasses charts O).Finite
  rows : Matching A.ordinary B.stable
  hasMatches : rows.ExistsMatches
  determines : rows.Determines

namespace Term

variable {A B : Input F V} {D : A.X.Datum} (e : Term A B D)

/-- Transfer on tests characterized by its matching rows. -/
def transfer : A.ordinary.Q →ₗ[ℂ] B.stable.Q :=
  (transferDescent _ _ e.rows e.hasMatches e.determines).exists.choose

/-- The lower coefficients summed over the corresponding stable classes. -/
def unionSum (d : B.Class → Dist B.ordinary) (O : A.Class) : Dist B.ordinary :=
  letI := (e.finite O).fintype
  ∑ P : ↥(endoscopicClasses e.charts O), d P.val

/-- A summand in the endoscopic expansion, using a lift of stable test classes. -/
def contribution (s : B.Lift) (d : B.Class → Dist B.ordinary) (O : A.Class) : Dist A.ordinary :=
  (Coefficient.mwCoefficient e.globalData : ℂ) • e.transfer.dualMap (s.val.dualMap (e.unionSum d O))

end Term

/-- One representative of each included class, with its lower setting. -/
structure Family {I : Type u} (A : I → Input F V) (i : I) where
  J : Type
  [finite : Fintype J]
  datum : J → (A i).X.Datum
  included : ∀ j, (A i).Included (datum j)
  distinct : ∀ j k, (datum j).Equivalent (datum k) → j = k
  exhaustive : ∀ D, (A i).Included D → ∃ j, (datum j).Equivalent D
  lower : J → I
  term : ∀ j, Term (A i) (A (lower j)) (datum j)

attribute [instance] Family.finite

/-- A family closed under the endoscopic data in the recursion. -/
structure System (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) where
  I : Type u
  input : I → Input F V
  family : ∀ i, Family input i

namespace System

variable (S : System F V)

abbrev Inner := {i : S.I // (S.input i).X.QuasiSplitInner}
abbrev Lifts := ∀ i : S.I, (S.input i).Lift
abbrev Values (i : S.I) := (S.input i).Class → Dist (S.input i).ordinary

def child (i : S.I) (j : (S.family i).J) : S.Inner :=
  ⟨(S.family i).lower j, ((S.family i).term j).inner⟩

def rank (i : S.Inner) : ℕ := (S.input i.val).X.dimSC

/-- The sum over proper data in the inner case, and over all data otherwise. -/
def transferred (s : S.Lifts) (i : S.I) (d : ∀ j, S.Values (S.child i j).val) : S.Values i :=
  fun O => ∑ j, ((S.family i).term j).contribution (s _) (d j) O

/-- MW VI.5.2 with representatives for stable test classes made explicit. -/
def stableWith (s : S.Lifts) : ∀ i : S.Inner, S.Values i.val :=
  (measure S.rank).wf.fix fun i rec =>
    (S.input i.val).invariant - S.transferred s i.val fun j =>
      rec (S.child i.val j) (((S.family i.val).term j).smaller i.property)

/-- Stable coefficient in the chosen auxiliary and measure coordinates. -/
def SA (i : S.Inner) : S.Values i.val := S.stableWith (fun k => (S.input k).lift) i

/-- MW VI.5.4. For the maximal datum of a quasi-split inner triplet,
the stable coefficient itself enters with coefficient one. -/
def AE (i : S.I) : S.Values i :=
  S.transferred (fun k => (S.input k).lift) i (fun j => S.SA (S.child i j)) +
    if h : (S.input i).X.QuasiSplitInner then S.SA ⟨i, h⟩ else 0

end System

end Langlands.Stabilization.Descent.GeometricCoefficients
