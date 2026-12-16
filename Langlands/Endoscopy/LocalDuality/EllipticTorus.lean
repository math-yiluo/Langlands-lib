import Langlands.Endoscopy.LocalDuality.FundamentalClasses
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Local elliptic maximal tori and the simply connected preimage -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup

universe u

/-- Ellipticity of a maximal torus, tested on cocharacters of its preimage in
 the simply connected cover of the derived subgroup. -/
def IsEllipticChoice (F K : Type u) [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G) : Prop :=
  ∀ ν : a.scLattice K, (∀ σ : K ≃ₐ[F] K, torusAction F K a.scTorus σ ν = ν) → ν = 0

/-- A quasi-split group over a nonarchimedean local field admits an elliptic
maximal torus. No unramifiedness condition is imposed on the group. -/
def LocalEllipticTorusStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))), IsQuasiSplit G →
    ∃ a : Choice F G, IsEllipticChoice F K a

end Langlands.Endoscopy.LocalDuality
