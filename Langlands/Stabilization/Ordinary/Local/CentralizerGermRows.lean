import Langlands.Stabilization.Ordinary.Local.CentralizerGermSlice
import Langlands.Stabilization.Ordinary.Local.InvariantGermRecursion
import Langlands.Stabilization.Local.GeometricIndices

/-! # Regrouping weighted orbital expansions on the connected centralizer -/

noncomputable section
open CategoryTheory Filter Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Classical CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M R : SourceSpace F}
    {L : SourceLevi X M} {A : GermCentre R} {U : GermCentre X}

/-- A weighted orbital expansion for one Levi containing the input group. -/
structure CentralizerGermRow (A : GermCentre R) where
  Y : SourceSpace F
  K : SourceLevi Y R
  B : GermCentre Y
  identity : 1 ∈ B.param.fibre B.c
  I : InvariantInputs K
  lower : ∀ i : I.Λ, InvariantInputs (I.levis i).upper
  u : ∀ i : I.Λ, Dist R.tests →ₗ[ℂ] sourceGeom (I.levis i).Y
  g : Dist R.tests →ₗ[ℂ] sourceGeom Y
  expansion : RawOrbitalExpansion I A lower u B ((sourceGeom Y).subtype.comp g)

namespace CentralizerGermRow
variable (H : CentralizerGermRow A)

/-- `none` denotes the whole Levi of this row. -/
def space : Option H.I.Λ → SourceSpace F
  | none => H.Y
  | some j => (H.I.levis j).Y

def coefficient : ∀ j, Dist R.tests →ₗ[ℂ] sourceGeom (H.space j)
  | none => H.g
  | some j => H.u j

def value : ∀ j, sourceGeom (H.space j) → H.Y.tests.Test → ℂ
  | none => fun δ f => δ.val (H.Y.tests.classOf f)
  | some j => fun δ f => (H.lower j).J δ f

def term (x : Dist R.tests) (f : H.Y.tests.Test) (j : Option H.I.Λ) : ℂ :=
  H.value j (H.coefficient j x) f

end CentralizerGermRow

/-- Equality of the split components inside the ambient group. -/
def CentralizerGermSlice.SameSplit {Y : SourceSpace F} {B : GermCentre Y}
    (T : CentralizerGermSlice U B)
    (a : TwistedSplitComponent X.α) (b : TwistedSplitComponent Y.α) : Prop :=
  ∃ e : b.A.toGrp ≅ a.A.toGrp, e.hom ≫ a.i =
    b.i ≫ T.slice.iso.hom ≫ identityComponentι T.slice.model.Z ≫ T.slice.model.i

/-- Contribution indexed by one ambient Levi, after expanding each
centralizer parabolic separately. -/
def centralizerColumn {P : Type} [Fintype P] (H : P → CentralizerGermRow A)
    (I : InvariantInputs L) (d : ∀ p, X.tests.Test → (H p).Y.tests.Test)
    (π : ∀ p, Option (H p).I.Λ → Option I.Λ) (x : Dist R.tests) (f : X.tests.Test)
    (k : Option I.Λ) : ℂ :=
  ∑ p, ∑ j with π p j = k, (H p).term x (d p f) j

end

/-- The only possible ambient top term is the full parabolic's own top
term. It occurs precisely in the equal split component case. -/
def CentralizerGermRowsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M R : SourceSpace F}
    {L : SourceLevi X M} {A : GermCentre R} {U : GermCentre X}
    (I : InvariantInputs L) {P : Type} [Fintype P] (H : P → CentralizerGermRow A) (o : P)
    (T : CentralizerGermSlice U (H o).B)
    (a : TwistedSplitComponent X.α) (b : TwistedSplitComponent (H o).Y.α)
    (d : ∀ p, X.tests.Test → (H p).Y.tests.Test)
    (π : ∀ p, Option (H p).I.Λ → Option I.Λ)
    (c : X.tests.Q →ₗ[ℂ] (H o).Y.tests.Q),
    (∀ p, equisingularSupport (H o).K ≤ equisingularSupport (H p).K) →
    (∀ p j, π p j = none ↔ p = o ∧ j = none ∧ T.SameSplit a b) →
    (T.SameSplit a b → ∀ f : X.tests.Test, ∀ δ ∈ (H o).B.distributions,
      δ ((H o).Y.tests.classOf (d o f)) = δ (c (X.tests.classOf f))) →
    ∀ f : X.tests.Test, ∀ᶠ x in A.near (equisingularSupport (H o).K),
      ∀ hx : x ∈ sourceGeom R,
      ∑ p, (H p).I.J ⟨x, hx⟩ (d p f) =
        (if T.SameSplit a b then c.dualMap ((H o).g x).val (X.tests.classOf f) else 0) +
        ∑ k, centralizerColumn H I d π x f (some k)

end Langlands.Stabilization.Ordinary.Local
