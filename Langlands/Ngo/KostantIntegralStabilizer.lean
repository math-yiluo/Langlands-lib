import Langlands.Ngo.IntegralOrbitTorsor
import Langlands.Ngo.OrdinaryFullCount

/-! # Integral points of the full Kostant stabilizer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open ToralTwist Nonstandard Nonstandard.ReductiveLieOrbit
universe u i y
attribute [local instance] PinnedOrbit.affine

/-- Under the specified generic inclusion, the full section model detects
integrality in the ambient group over any valued extension. -/
def KostantIntegralStabilizerStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D : BasedDatum.{i,u,y}} {k : Type u} [Field k] [Algebra k ↥𝒪[F]]
    {ρ : EtaleRightTorsor (Spec (.of ↥𝒪[F])) (basedAutomorphisms D.datum D.base)}
    {A : ToralTwist (Spec.algebraMap k ↥𝒪[F]) ρ (basedAutomorphisms D.datum D.base).subtype}
    {W : A.Weyl} {c : Over.mk (Spec.algebraMap ↥𝒪[F] F) ⟶ A.base.bundle}
    {J : CameralTorus W c} {s : ReductiveLieOrbit J.group}
    {P : PinnedOrbit (A := D) A (J := J) s} (K : KostantOrbit P)
    (a : Over.mk (𝟙 (Spec (.of ↥𝒪[F]))) ⟶ A.base.bundle)
    (ha : c.left = Spec.algebraMap ↥𝒪[F] F ≫ a.left)
    (M : IntegralModel ↥𝒪[F] F J.group.toGrp), K.IsSectionModel a ha M →
    ∀ (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L],
      s.IntegralStabilizer M L

end Langlands.Ngo
