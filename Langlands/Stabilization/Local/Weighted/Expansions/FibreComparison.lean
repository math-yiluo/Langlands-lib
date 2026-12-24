import Langlands.Stabilization.Local.Weighted.Expansions.ClassComparison
import Langlands.Stabilization.Local.Weighted.Expansions.LocalCoefficient
import Langlands.Stabilization.Local.Weighted.Expansions.PowerChart
import Langlands.Stabilization.Local.Weighted.CentralComparisonStatement

/-! # Class and integral comparison at a single transfer fibre -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Endoscopy.Weighted.LogGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {O : Set (rationalPoints M.G)}
  {e : LocalWeightedDatum M (WeilAt F)} {A : AmbientTransfers X e}
  {D : StableFibres e.Y} {c : D.T} {Z : SourceParameters M O}
  {laws : DescentLaws.{0}} {H : CentralChart L O} {P : LocalPull A D c Z H.I} {N : ℕ}

/-- The scalar expansion before applying the common power. `W` is evaluated
on the translated input, `w` on the untranslated one. -/
def LocalCoefficient.Develops (R : LocalCoefficient laws H P N)
    (W : Torus F H.I → Dist X.tests) (w : Dist X.tests)
    (b : X.tests.Q → Germ (atOne F H.I) ℂ) (ρ : ∀ J, R.row.Ambient J) : Prop :=
  ∀ f : X.tests.Q, ∃ g, Equivalent H.S H.d (fun a => W a f) g ∧
    germ F H.I g = germ F H.I (fun _ => w f) + b f +
      ∑ J ∈ classes H.S H.n,
        (testCoefficient (rationalU F N H.S H.n J) (orbitalTest Z.p (L.constant laws)) (ρ J) f).val

/-- Source translation without a choice of coordinates on the supported dual. -/
def moveInput (H : CentralChart L O) (v : Dist M.tests) (a : Torus F H.I) : Dist M.tests :=
  (CentralTranslation.invariantMap (H.measures a)).dualMap v

set_option maxHeartbeats 1600000 in
/-- The two expansions of III.7.4(3), with the endoscopic one given on the
individual datum and with the same induced coefficients at intermediate Levis. -/
structure FibreExpansion (U : ComparisonDomain) (C : ComparisonInputs t L)
    (laws : DescentLaws.{0}) (i : C.E.Idx) (D : StableFibres (C.E.levi i).Y) (c : D.T) where
  O : Set (rationalPoints M.G)
  Z : SourceParameters M O
  H : CentralChart L O
  P : LocalPull (C.E.ambient i) D c Z H.I
  N : ℕ
  pos : 0 < N
  R : LocalCoefficient laws H P N
  weights : OrbitalWeights.{0,0,0,0,0,0} R.row
  δ : stableFibre P.transfer.p' P.transfer.s
  exceptional : R.row.U → Prop
  reduction : ClassReduction.{0,0,0,0,0,0,0,0,0} weights δ exceptional
  T : Type
  [finite : Fintype T]
  middle : T → MiddleTerm U t L H.I
  primed : Torus F P.K → stableGeom (C.E.levi i).Y
  moves : ∀ᶠ a in 𝓝 (1 : Torus F H.I), (∀ α ∈ H.S, eval α a ≠ 1) →
    (C.E.levi i).transfer.dualMap (primed (torusMap P.mat a)).val =
      moveInput H (P.transfer.fibre δ).val a
  ordinary : R.Develops (fun a => C.invariant.integral (moveInput H (P.transfer.fibre δ).val a))
    (C.invariant.integral (P.transfer.fibre δ).val)
    (fun f => ∑ j, germ F H.I fun a => (middle j).rows.invariant.integral
      ((middle j).coefficient a).val f) (fun J => weights.rho J (P.transfer.fibre δ))
  endoscopic : R.Develops
    (fun a => (C.E.ambient i).individual (C.stable i) (primed (torusMap P.mat a)).val)
    ((C.E.ambient i).individual (C.stable i) δ.val)
    (fun f => ∑ j, germ F H.I fun a => (middle j).rows.E.integral (middle j).rows.stable
      ((middle j).coefficient a).val f) reduction.rho

attribute [instance] FibreExpansion.finite

variable {U : ComparisonDomain} {C : ComparisonInputs t L} {i : C.E.Idx}
  {D₀ : StableFibres (C.E.levi i).Y} {c₀ : D₀.T}

def FibreExpansion.Compares (V : FibreExpansion U C laws i D₀ c₀) : Prop :=
  ∀ J ∈ classes V.H.S V.H.n, V.reduction.rho J = V.weights.rho J (V.P.transfer.fibre V.δ)

/-- Compare the maximal class as well, using the regular assertion on
nearby translates and induction for the intermediate integrals. -/
def FibreComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (t : LocalTriplet X) (L : SourceLevi X M) (U : ComparisonDomain) (C : ComparisonInputs t L)
    (laws : DescentLaws.{0}) (i : C.E.Idx) (D : StableFibres (C.E.levi i).Y) (c : D.T)
    (V : FibreExpansion U C laws i D c),
    V.δ.val ∈ D.over c ∧
    (C.E.levi i).transfer.dualMap V.δ.val ∈ comparisonGenerators U C laws ∧
    ((∀ j, ¬ V.exceptional j) → V.Compares) ∧
    (LocalInductionHypotheses (ComparisonAssertion U) t L →
      C.expands → EndoscopicWeightedIdentityRegular C →
        V.Compares ∧ (C.E.ambient i).individual (C.stable i) V.δ.val =
          C.invariant.integral ((C.E.levi i).transfer.dualMap V.δ.val))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.FibreExpansion
#check Langlands.Stabilization.Local.Weighted.Expansions.FibreComparisonStatement
