import Langlands.Stabilization.Elliptic.AdelicVolume
import Langlands.Stabilization.Geometric.Descent.Weights
import Mathlib.Algebra.Module.ZLattice.Covolume

/-! # Height lattice covolumes and the absolute Tamagawa factors -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Conventions

open Global Global.AdelicGroupPoints GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Elliptic Geometric.Descent

/-- The lattice dual to an integral basis of rational characters in its dual coordinates. -/
def heightCovolume {r : ℕ} (dx : Measure (Fin r → ℝ)) : ℝ :=
  ZLattice.covolume (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin r)))) dx

section
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The product prescription using the section of an `AdelicVolume`. -/
def SplitsAdelic (m : AdelicVolume F G) (dx : Measure (Fin m.rank → ℝ))
    (ds : Measure (normOneSubgroup F G)) (dg : Measure (AdelicGroupPoints F G)) : Prop :=
  letI := m.affine
  letI := m.finiteType
  (dx.prod ds).map (fun p => m.lift p.1 * p.2.val) = dg

/-- Measure on the norm-one rational quotient for the specified subgroup measure. -/
def rationalFibreMeasure (m : AdelicVolume F G) (ds : Measure (normOneSubgroup F G)) :
    Measure (NormOneRationalQuotient F G) :=
  letI := m.affine
  letI := m.finiteType
  LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
    (isDiscrete_rationalNormOneSubgroup F G) ds

end

/-- The analytic normalization and its effect on the arithmetic factors in descent. -/
def TamagawaMeasureStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F))),
  (∀ (m : AdelicVolume F G) (dx : Measure (Fin m.rank → ℝ)) [dx.IsAddHaarMeasure],
    letI := m.affine
    letI := m.finiteType
    let b := Measure.addHaarScalarFactor dx volume
    0 < heightCovolume dx ∧ heightCovolume dx = b ∧
    ∀ (dg : Measure (AdelicGroupPoints F G)) [dg.IsHaarMeasure],
      letI := m.haar
      let a := Measure.haarScalarFactor dg m.full
      ∀ (ds : Measure (normOneSubgroup F G)) [SFinite ds],
        (SplitsAdelic m dx ds dg ↔ ds = (a / b) • m.normOne) ∧
        (SplitsAdelic m dx ds dg →
          rationalFibreMeasure m ds = (a / b) • m.quotient ∧
          (rationalFibreMeasure m ds).real Set.univ = a / heightCovolume dx * m.covolume)) ∧
  (∀ (c : Choice F G) (m : AdelicVolume F G), KottwitzVolume c m →
    ∀ (dx : Measure (Fin m.rank → ℝ)) [dx.IsAddHaarMeasure]
      (ds : Measure (normOneSubgroup F G)) [SFinite ds], SplitsAdelic m dx ds m.full →
      (rationalFibreMeasure m ds).real Set.univ =
        (heightCovolume dx)⁻¹ * (tamagawaFactor c : ℝ)) ∧
  (∀ (c : Choice F G) (m : AdelicVolume F c.torus.toGrp), OnoVolume c m →
    ∀ (dx : Measure (Fin m.rank → ℝ)) [dx.IsAddHaarMeasure]
      (ds : Measure (normOneSubgroup F c.torus.toGrp)) [SFinite ds], SplitsAdelic m dx ds m.full →
      (rationalFibreMeasure m ds).real Set.univ = (heightCovolume dx)⁻¹ *
        (Coefficient.tauOne (torusAction c) (torusAction_open c) : ℝ)) ∧
  ∀ (Q : GroupScheme (Spec (CommRingCat.of F))) (hQ : IsConnectedReductive Q)
    (S : Finset (Place F)) (x : rationalPoints Q) (q : G ⟶ Q)
    (c : Choice F G) (d : Choice F (descendant hQ x q))
    (m : AdelicVolume F G) (n : AdelicVolume F (descendant hQ x q)),
    KottwitzVolume c m → KottwitzVolume d n →
    ∀ (dx : Measure (Fin m.rank → ℝ)) [dx.IsAddHaarMeasure]
      (dy : Measure (Fin n.rank → ℝ)) [dy.IsAddHaarMeasure]
      (ds : Measure (normOneSubgroup F G)) [SFinite ds]
      (dt : Measure (normOneSubgroup F (descendant hQ x q))) [SFinite dt],
      SplitsAdelic m dx ds m.full → SplitsAdelic n dy dt n.full →
      stableWeight hQ S x q c d = stableIndicator hQ S x *
        ((heightCovolume dx * (rationalFibreMeasure m ds).real Set.univ : ℝ) : ℂ) *
        ((heightCovolume dy * (rationalFibreMeasure n dt).real Set.univ : ℝ) : ℂ)⁻¹

end Langlands.Stabilization.Conventions
