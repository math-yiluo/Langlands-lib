import Langlands.Stabilization.Ordinary.Local.EllipticUnipotentStableGermSupport
import Langlands.Stabilization.Ordinary.Local.StableDefectGermExpansion
import Langlands.Stabilization.Ordinary.Local.ParabolicGermTests

/-! # The stable diagonal on restricted unstable tests -/

open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false
universe w

namespace Langlands.Stabilization.Ordinary.Local

/-- The passage from (3.5)–(3.6) to (3.7) for the stable source, at a fibre
where the unstable ambient test is locally cuspidal. -/
def StableCentralDiagonalStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (S : StableInputs t L) (B : LocalSystemB X)
    (D : GermCentre M) (U : GermCentre X) (P : StabilityDomain) (Q : StableGermDomain)
    (laws : RowLaws.{0}) {I : Type} {Y : I → SourceSpace F} (A : ∀ i, SourceLevi M (Y i))
    {K : Type} [Finite K] {Z : K → SourceSpace F} (R : ∀ k, SourceLevi X (Z k)),
    L.L.IsProper → M.LeviCover Y A → X.LeviCover Z R →
    (∀ i (r : (A i).L.regular), (A i).L.ambient r ∈ L.L.regular →
      Nonempty (StableRegularDescent S B laws.toDescentLaws (A i) r)) →
    LocalInductionHypotheses (StabilityAssertion P) t L →
    LocalInductionHypotheses (StableGermAssertion Q) t L →
    let s := stableRow M.tests (sourceRows M S.levi)
    let N := X.elliptic ⊓ stableKernel X.tests (sourceRows X S.ambient)
    (∀ f ∈ N, ∀ p ∈ L.L.regular, EllipticAt M.α p.val → S.integral B (s p) f = 0) →
    S.Equisingular B →
    stableSourceOver M S.levi (D.param.fibre D.c) ≤
      Submodule.span ℂ (cuspidalStabilityGenerators P S B D laws.toDescentLaws) →
    ∀ (H : Type) [Fintype H] (m : H → StableGermTerm P Q S D)
      (g : Dist M.tests →ₗ[ℂ] Dist X.tests),
    let V := stableEquisingularSupport L S.levi
    let J := ∑ i, ((m i).rows.integral B).comp (m i).g
    D.Expansion U V (S.integral B) J g →
    let E := S.integral B
    let T := Germs.locallyCuspidal U ⊓ stableKernel X.tests (sourceRows X S.ambient)
    let W := stableSourceOver M S.levi (D.param.fibre D.c)
    let F₀ := regularNear M.tests D.index {D.c} ⊓ 𝓟 L.L.regular
    FiniteDimensional ℂ W ∧
    (∃ ε : X.tests.Q →ₗ[ℂ] M.tests.Test, ∀ f : X.tests.Q,
      (∀ δ ∈ W, δ (M.tests.classOf (ε f)) = E δ f) ∧
      (f ∈ T → ∀ᶠ i in F₀, s i (M.tests.classOf (ε f)) = E (s i) f)) ∧
    ∀ f ∈ T,
      (∀ᶠ i in F₀, g (s i) f = 0 ∧ E (s i) f = E (D.ordinary (s i)) f) ∧
      (∀ (J' : Type w) [Fintype J'] (b : Module.Basis J' ℂ W),
        ∀ᶠ i in F₀, E (s i) f = ∑ j, rowGermCoord b (D.ordinary (s i)) j * E (b j).val f) ∧
      (∀ q : M.tests.Q, (∀ᶠ i in F₀, s i q = E (s i) f) ↔ ∀ δ ∈ W, δ q = E δ f) ∧
      ((∀ᶠ i in F₀, E (s i) f = 0) ↔ ∀ δ ∈ W, E δ f = 0) ∧
      ((∀ᶠ a in 𝓝 D.c, a ∈ equisingularValues L D →
        EquisingularClass L true (D.param.fibre a) ∧ Nonempty (OrbitRepresentatives M.α (D.param.fibre a))) →
        ∀ᶠ δ in D.near V, g δ f = 0 ∧ E δ f = E (D.ordinary δ) f)

end Langlands.Stabilization.Ordinary.Local
