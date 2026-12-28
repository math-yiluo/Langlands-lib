import Langlands.Endoscopy.Transfer.SemisimpleDescent
import Langlands.Stabilization.Local.Weighted.GermConsequences

/-! # Local descent from the regular rows of a semisimple slice -/

open CategoryTheory Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Transfer.Descent Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M R : SourceSpace F}

/-- The regular rows of Harish-Chandra descent near the identity in the
connected centralizer. The units allow different choices of Haar coordinates. -/
structure CentralizerGermSlice (D : GermCentre M) (A : GermCentre R) where
  slice : Slice M.α R.G
  untwisted : R.α = Iso.refl _
  center : slice.point ∈ D.param.fibre D.c
  identity : 1 ∈ A.param.fibre A.c
  locus : Set (Regular R.α)
  ambient : locus → Regular M.α
  image : ∀ p, (ambient p).val = slice.embed p.val.val
  weight : locus → ℂˣ
  parameter : A.param.T → D.param.T
  specializes : parameter A.c = D.c
  compatible : ∀ p : locus, D.index (ambient p) = parameter (A.index p.val)
  localRows : ∀ᶠ x in 𝓝 A.c,
    ContinuousAt parameter x ∧ Detects R.tests (classFilter A.index x) locus

variable {D : GermCentre M} {A : GermCentre R}

/-- A map on quotients with the prescribed regular descent equations. -/
def CentralizerGermSlice.Realizes (S : CentralizerGermSlice D A)
    (c : M.tests.Q →ₗ[ℂ] R.tests.Q) : Prop :=
  ∀ (f : M.tests.Q) (p : S.locus), R.tests.eval p.val (c f) =
    (S.weight p : ℂ) * M.tests.eval (S.ambient p) f

end

/-- Linear realization of local descent, independence, transport of support
and commutation with the ordinary germ over the whole semisimple fibre. -/
def CentralizerGermSliceStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M R : SourceSpace F}
    {D : GermCentre M} {A : GermCentre R} (S : CentralizerGermSlice D A),
    (∀ f : M.tests.Test, ∃ g : R.tests.Test, ∀ p : S.locus,
      R.tests.eval p.val (R.tests.classOf g) =
        (S.weight p : ℂ) * M.tests.eval (S.ambient p) (M.tests.classOf f)) →
    (∃ c, S.Realizes c) ∧ ∀ c, S.Realizes c →
      (∀ᶠ x in 𝓝 A.c, ∀ δ ∈ geometricAt R.tests (classFilter A.index x),
        c.dualMap δ ∈ geometricAt M.tests (classFilter D.index (S.parameter x))) ∧
      (∀ δ ∈ A.distributions, c.dualMap δ ∈ D.distributions) ∧
      Tendsto c.dualMap (nearClasses R.tests A.index {A.c}) (nearClasses M.tests D.index {D.c}) ∧
      ∀ᶠ δ in nearClasses R.tests A.index {A.c},
        c.dualMap (A.ordinary δ) = D.ordinary (c.dualMap δ) ∧
        ∀ c', S.Realizes c' → c.dualMap δ = c'.dualMap δ

end Langlands.Stabilization.Ordinary.Local
