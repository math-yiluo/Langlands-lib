import Langlands.Endoscopy.SimultaneousTransfer.LocalCoordinates

/-! # The auxiliary orbital sum of Mœglin–Waldspurger X.3.5 (1) -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local
open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F} {Y : StableSpace F}

/-- Evaluate the X.3.5 (1) sum on a class in `I(M,ω)`. The component index is
on the neutral orbital integral and the sum omits the square root of the twist determinant. -/
def auxiliarySum (A : LocalMatching M Y) (p : A.N.rows Y.E)
    (R : A.N.Representatives Y.E p.val) : M.tests.Q →ₗ[ℂ] ℂ :=
  ∑ y ∈ R.reps, (A.N.extend Y.E A.A.Δ p.val y.val * (M.D.index y : ℂ)⁻¹) • M.tests.eval y

/-- Consistent representatives as in the simultaneous transfer rows. -/
def auxiliaryValue (A : LocalMatching M Y) (p : A.N.rows Y.E) : M.tests.Q →ₗ[ℂ] ℂ :=
  auxiliarySum A p (NormData.consistent (A.reps p))

/-- Independence of the transversal, the auxiliary character law and covariance
under a normalized change of auxiliary data. -/
def AuxiliaryCovariance : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching M Y) (p : A.N.rows Y.E),
    (∀ R : A.N.Representatives Y.E p.val, auxiliarySum A p R = auxiliaryValue A p) ∧
    (∀ (q : A.N.rows Y.E) (c : rationalPoints Y.E.C.toGrp),
      geometricConjugate Y.φ (Y.E.includeCenter c * p.val.val) q.val.val →
      auxiliaryValue A q = ((Y.S.χ c)⁻¹ : ℂˣ).val • auxiliaryValue A p) ∧
    ∀ {V : StableSpace F} (B : LocalMatching M V) (C : Transition Y.S V.S) (I : ChartIso Y.θ V.θ),
      Transition.Normalization A.A B.A C I → ∀ q : B.N.rows V.E,
      I.paired Y.E V.E p.val q.val →
      auxiliaryValue B q = (C.weight p.val.val q.val.val : ℂ) • auxiliaryValue A p ∧
      ∀ (x y : M.tests.Q) (s : ℂ),
        (auxiliaryValue B q x = s * auxiliaryValue B q y ↔
         auxiliaryValue A p x = s * auxiliaryValue A p y)

/-- Evaluation of transfer, local constancy on the regular rows, and local recovery
of a common proportionality factor wherever a constant term detects it. -/
def AuxiliaryEvaluation : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching M Y) (laws : DescentLaws.{u}) (h : A.rows.ExistsMatches),
    (∀ (p : A.N.rows Y.E) (x : M.tests.Q), Y.tests.eval p.val (A.transfer laws h x) =
      A.N.twistRoot * auxiliaryValue A p x) ∧
    (∀ x : M.tests.Q, IsLocallyConstant (fun p : A.N.rows Y.E => auxiliaryValue A p x)) ∧
    ∀ {G : SourceSpace F} (L : SourceLevi G M) (f : G.tests.Q) (x : M.tests.Q)
      (s : A.N.rows Y.E → ℂ),
      (∀ p, auxiliaryValue A p x = s p * auxiliaryValue A p (L.constant laws f)) →
      IsLocallyConstant (fun p : {p : A.N.rows Y.E // auxiliaryValue A p (L.constant laws f) ≠ 0} =>
        s p.val)

/-- Two properties of the auxiliary sum in the nonarchimedean case. -/
def AuxiliarySumStatement : Prop := AuxiliaryCovariance.{u} ∧ AuxiliaryEvaluation.{u}

end Langlands.Stabilization.Local
