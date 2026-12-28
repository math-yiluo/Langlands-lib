import Langlands.Stabilization.Ordinary.Local.CentralizerGermRows

/-! # Weighted orbital germ descent at a semisimple element -/

noncomputable section
open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Classical CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M R : SourceSpace F}
    {L : SourceLevi X M}

/-- Harish-Chandra descent on the two end groups and parabolic descent
on the raw weighted integrals, in fixed Haar coordinates. -/
structure WeightedGermSlice (I : InvariantInputs L) (D : GermCentre M)
    (U : GermCentre X) (A : GermCentre R) where
  S : CentralizerGermSlice D A
  r : M.tests.Q →ₗ[ℂ] R.tests.Q
  input : S.Realizes r
  P : Type
  [finite : Fintype P]
  H : P → CentralizerGermRow A
  o : P
  T : CentralizerGermSlice U (H o).B
  compatible : ∀ x, L.L.chart.j (S.slice.embed x) = T.slice.embed ((H o).K.L.chart.j x)
  c : X.tests.Q →ₗ[ℂ] (H o).Y.tests.Q
  output : T.Realizes c
  a : TwistedSplitComponent X.α
  b : TwistedSplitComponent (H o).Y.α
  d : ∀ p, X.tests.Test → (H p).Y.tests.Test
  π : ∀ p, Option (H p).I.Λ → Option I.Λ
  support : ∀ p, equisingularSupport (H o).K ≤ equisingularSupport (H p).K
  maps : ∀ᶠ x in A.near (equisingularSupport (H o).K), r.dualMap x ∈ equisingularSupport L
  labels : ∀ p j, π p j = none ↔ p = o ∧ j = none ∧ T.SameSplit a b
  full : T.SameSplit a b → ∀ (f : X.tests.Test) (p : T.locus),
    (H o).Y.tests.eval p.val ((H o).Y.tests.classOf (d o f)) =
      (T.weight p : ℂ) * X.tests.eval (T.ambient p) (X.tests.classOf f)
  descent : ∀ f : X.tests.Test, ∀ᶠ x in A.near (equisingularSupport (H o).K),
    ∀ (hx : x ∈ sourceGeom R) (hy : r.dualMap x ∈ sourceGeom M),
    I.J ⟨r.dualMap x, hy⟩ f = ∑ p, (H p).I.J ⟨x, hx⟩ (d p f)

attribute [instance] WeightedGermSlice.finite

namespace WeightedGermSlice
variable {I : InvariantInputs L} {D : GermCentre M} {U : GermCentre X}
    {A : GermCentre R} (W : WeightedGermSlice I D U A)

abbrev near := A.near (equisingularSupport (W.H W.o).K)

/-- Proper Levi induction. An absent column has zero germ. In a present
column the same unipotent germ supplies all the row coefficients, and
the singular descent identity holds on the whole unipotent fibre. -/
def Proper (k : I.Λ) (J : InvariantInputs (I.levis k).upper)
    (u : Dist M.tests →ₗ[ℂ] sourceGeom (I.levis k).Y) : Prop :=
  ((∀ p j, W.π p j ≠ some k) ∧ ∀ᶠ x in W.near, u (W.r.dualMap x) = 0) ∨
  ∃ (Z : SourceSpace F) (V : GermCentre Z) (B : GermCentre (I.levis k).Y)
    (s : CentralizerGermSlice B V) (q : (I.levis k).Y.tests.Q →ₗ[ℂ] Z.tests.Q)
    (v : Dist R.tests →ₗ[ℂ] V.distributions)
    (e : ∀ p j, V.distributions →ₗ[ℂ] sourceGeom ((W.H p).space j)),
    s.slice.point = (I.levis k).lower.L.chart.j W.S.slice.point ∧ s.Realizes q ∧
    (∀ᶠ x in W.near, (u (W.r.dualMap x)).val = q.dualMap (v x).val) ∧
    (∀ p j, W.π p j = some k → ∀ᶠ x in W.near,
      (W.H p).coefficient j x = e p j (v x)) ∧
    ∀ (δ : V.distributions) (y : sourceGeom (I.levis k).Y), y.val = q.dualMap δ.val →
      ∀ f : X.tests.Test, J.J y f =
        ∑ p, ∑ j with W.π p j = some k, (W.H p).value j (e p j δ) (W.d p f)

/-- The full centralizer germ, transported when the split components agree. -/
def descended (x : Dist R.tests) : Dist X.tests :=
  if W.T.SameSplit W.a W.b then W.c.dualMap ((W.H W.o).g x).val else 0

end WeightedGermSlice
end

/-- Cancellation of the proper terms gives descent of the top germ on
all sufficiently near equisingular geometric inputs. -/
def NoncentralGermDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M R : SourceSpace F}
    {L : SourceLevi X M} {I : InvariantInputs L}
    {D : GermCentre M} {U : GermCentre X} {A : GermCentre R}
    (W : WeightedGermSlice I D U A)
    (J : ∀ k : I.Λ, InvariantInputs (I.levis k).upper)
    (u : ∀ k : I.Λ, Dist M.tests →ₗ[ℂ] sourceGeom (I.levis k).Y)
    (g : Dist M.tests →ₗ[ℂ] Dist X.tests),
    RawOrbitalExpansion I D J u U g → (∀ k, W.Proper k (J k) (u k)) →
    Tendsto W.r.dualMap W.near (D.near (equisingularSupport L)) ∧
    ∀ᶠ x in W.near, g (W.r.dualMap x) = W.descended x

end Langlands.Stabilization.Ordinary.Local
