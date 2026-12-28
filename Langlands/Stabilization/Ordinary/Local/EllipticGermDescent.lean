import Langlands.Stabilization.Ordinary.Local.EllipticGermRows
import Langlands.Stabilization.Ordinary.Local.NoncentralGermDescent

/-! # Elliptic descent of an individual endoscopic germ -/

noncomputable section
open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Classical

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {Ω J : Type}

/-- One family of inputs in the elliptic calculation. Only the Levi
representatives have source centralizer slices. The same coefficient
appears in both transfer decompositions, as in III.8.4(2). -/
structure EllipticGermDescent (I : InvariantInputs L) (D : GermCentre M) (U : GermCentre X)
    (l : Filter Ω) (src : Ω → Dist M.tests) (i : J → ℂ) (row : Ω → J → Dist X.tests) where
  Y : Type
  [finite : Fintype Y]
  levi : Set Y
  c : Y → ℂ
  R : levi → SourceSpace F
  A : ∀ y, GermCentre (R y)
  W : ∀ y, WeightedGermSlice I D U (A y)
  δ : ∀ y, Ω → Dist (R y).tests
  tends : ∀ y, Tendsto (δ y) l (W y).near
  source : ∀ᶠ x in l, src x = ∑ y : levi, c y.val • (W y).r.dualMap (δ y x)
  same : Prop
  components : ∀ y, (W y).T.SameSplit (W y).a (W y).b ↔ same
  active : Set J
  empty : ¬same → active = ∅
  zero : ∀ᶠ x in l, ∀ j ∉ active, row x j = 0

attribute [instance] EllipticGermDescent.finite

namespace EllipticGermDescent

variable {I : InvariantInputs L} {D : GermCentre M} {U : GermCentre X}
    {l : Filter Ω} {src : Ω → Dist M.tests} {i : J → ℂ} {row : Ω → J → Dist X.tests}
    (E : EllipticGermDescent I D U l src i row)

/-- Factor the barred transfers through ordinary descent on each Levi
representative and compare on the centralizer before that descent. -/
def Reduction : Prop :=
  E.same → ∀ᶠ x in l, ∃ Z : EllipticGermRows i (row x) E.active E.levi E.c,
    Z.Descent ∧ Z.Nonstandard ∧ ∀ y : E.levi,
      let W := E.W y
      let H := W.H W.o
      ∃ f : ∀ b, H.Y.tests.Q →ₗ[ℂ] (Z.barred b).Q,
        (∀ b, (Z.push b y.val).dualMap (Z.σ b) = W.c.dualMap ((f b).dualMap (Z.σ b))) ∧
        ∑ b, Z.w b • (f b).dualMap (Z.σ b) = (H.g (E.δ y x)).val

end EllipticGermDescent
end

/-- The common calculation with arbitrary upper weights and its application
to the individual transfer sum with matrix indices. -/
def EllipticGermDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {I : InvariantInputs L} {D : GermCentre M} {U : GermCentre X}
    {Ω : Type} {l : Filter Ω}
    (K : ∀ k : I.Λ, InvariantInputs (I.levis k).upper)
    (u : ∀ k : I.Λ, Dist M.tests →ₗ[ℂ] sourceGeom (I.levis k).Y)
    (g : Dist M.tests →ₗ[ℂ] Dist X.tests), RawOrbitalExpansion I D K u U g →
    (∀ {J : Type} [Fintype J] {src : Ω → Dist M.tests} {i : J → ℂ} {row : Ω → J → Dist X.tests}
      (E : EllipticGermDescent I D U l src i row), E.Reduction →
      (∀ y k, (E.W y).Proper k (K k) (u k)) →
      ∀ᶠ x in l, ∑ j, i j • row x j = g (src x)) ∧
    ∀ {e : LocalWeightedDatum M (WeilAt F)} (T : AmbientTransfers X e)
      (δ : Ω → Dist e.Y.tests) (h : ∀ j, Dist e.Y.tests →ₗ[ℂ] Dist (T.E.target j).Y.tests)
      (E : EllipticGermDescent I D U l (e.transfer.dualMap ∘ δ)
        (fun j => matrixEndoscopicFactor e.datum (T.E.entry j).datum)
        (fun x j => (T.E.entry j).transfer.dualMap (h j (δ x)))),
      E.Reduction → (∀ y k, (E.W y).Proper k (K k) (u k)) →
      ∀ᶠ x in l, endoscopicWeighted (fun j => (T.E.entry j).entry) (matrixCenterIndex e.datum)
        h (δ x) = g (e.transfer.dualMap (δ x))

end Langlands.Stabilization.Ordinary.Local
