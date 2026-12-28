import Langlands.Stabilization.Ordinary.Local.CentralizerGermSlice

/-! # Stable descent and its image on the distinguished fibre -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M R : SourceSpace F}
    {D : GermCentre M} {A : GermCentre R} {m : StableSource M} {r : StableSource R}

/-- Stable coordinates at the regular points of a semisimple slice.
The stable normalization is independent of the ordinary one. -/
structure StableCentralizerSlice (D : GermCentre M) (A : GermCentre R)
    (m : StableSource M) (r : StableSource R) where
  S : CentralizerGermSlice D A
  weight : S.locus → ℂˣ
  domain : ∀ᶠ p in regularNear R.tests A.index {A.c}, p ∈ S.locus

namespace StableCentralizerSlice
variable (T : StableCentralizerSlice D A m r)

/-- A representative of the stable descent equations on invariant quotients. -/
def Realizes (c : M.tests.Q →ₗ[ℂ] R.tests.Q) : Prop :=
  ∀ (f : M.tests.Q) (p : T.S.locus), stableRow R.tests (sourceRows R r) p.val (c f) =
    (T.weight p : ℂ) * stableRow M.tests (sourceRows M m) (T.S.ambient p) f

/-- Arbitrarily small parts of the slice see all sufficiently near
ambient regular stable rows, up to Haar coordinates. -/
def Covers : Prop :=
  ∀ V ∈ 𝓝 A.c, ∀ᶠ i in regularNear M.tests D.index {D.c},
    ∃ p : T.S.locus, A.index p.val ∈ V ∧ ∃ u : ℂˣ, stableRow M.tests (sourceRows M m) i =
      (u : ℂ) • stableRow M.tests (sourceRows M m) (T.S.ambient p)

end StableCentralizerSlice

/-- Tests with locally vanishing stable orbital integrals, in invariant
test coordinates. -/
def stableLocalKernel (D : GermCentre M) (m : StableSource M) : Submodule ℂ M.tests.Q :=
  vanishing M.tests (regularNear M.tests D.index {D.c}) ⊔ stableKernel M.tests (sourceRows M m)

end

/-- Linear realization of stable descent. Regular coverage gives the
precise kernel on local tests and surjectivity on stable distributions. -/
def StableCentralizerSliceStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M R : SourceSpace F}
    {D : GermCentre M} {A : GermCentre R} {m : StableSource M} {r : StableSource R}
    (T : StableCentralizerSlice D A m r),
    (∀ f : M.tests.Test, ∃ g : R.tests.Test, ∀ p : T.S.locus,
      stableRow R.tests (sourceRows R r) p.val (R.tests.classOf g) =
        (T.weight p : ℂ) * stableRow M.tests (sourceRows M m) (T.S.ambient p)
          (M.tests.classOf f)) →
    (∃ c, T.Realizes c) ∧ ∀ c, T.Realizes c →
      stableLocalKernel D m ≤ (stableLocalKernel A r).comap c ∧
      (stableSourceOver R r (A.param.fibre A.c)).map c.dualMap ≤
        stableSourceOver M m (D.param.fibre D.c) ∧
      (T.Covers → stableLocalKernel D m = (stableLocalKernel A r).comap c ∧
        (stableSourceOver R r (A.param.fibre A.c)).map c.dualMap =
          stableSourceOver M m (D.param.fibre D.c))

end Langlands.Stabilization.Ordinary.Local
