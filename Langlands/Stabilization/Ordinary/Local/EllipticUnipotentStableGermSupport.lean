import Langlands.Stabilization.Ordinary.Local.StableEllipticFibre
import Langlands.Stabilization.Ordinary.Local.StableCuspidalDescent
import Langlands.Stabilization.Ordinary.Local.CuspidalStableCentral
import Langlands.Stabilization.Ordinary.Local.StableDefectGermExpansion
import Langlands.Stabilization.Ordinary.Local.StableGermFibreTesting

/-! # The stable top germ on the elliptic quotient -/

open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Support in the stable and induced parts of the fibre, expressed in any
basis with a specified subset spanning a subspace containing their sum. -/
def Germs.EllipticUnipotentStableGermSupport {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F}
    (U : GermCentre X) (W : Submodule ℂ (Dist X.tests)) (x : Dist X.tests) : Prop :=
  x ∈ W ∧ ∀ (J : Type) (b : Module.Basis J ℂ U.distributions) (s : Set J),
    (∀ y : U.distributions, y.val ∈ W → y ∈ Submodule.span ℂ (b '' s)) →
    ∀ j ∉ s, rowGermCoord b x j = 0

/-- The stable source case of the elliptic unipotent support assertion,
first on regular stable rows and then on nearby stable equisingular inputs. -/
def EllipticUnipotentStableGermSupportStatement : Prop :=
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
    let W := parabolicFibre U R laws.toDescentLaws ⊔ stableSourceOver X S.ambient (U.param.fibre U.c)
    let support := Germs.EllipticUnipotentStableGermSupport U W
    (∀ᶠ p in regularNear M.tests D.index {D.c} ⊓ 𝓟 L.L.regular, support (g (s p))) ∧
    ((∀ᶠ a in 𝓝 D.c, a ∈ equisingularValues L D →
      EquisingularClass L true (D.param.fibre a) ∧ Nonempty (OrbitRepresentatives M.α (D.param.fibre a))) →
      ∀ᶠ δ in D.near V, support (g δ))

end Langlands.Stabilization.Ordinary.Local
