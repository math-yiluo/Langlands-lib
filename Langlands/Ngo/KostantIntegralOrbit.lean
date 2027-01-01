import Langlands.Ngo.IntegralOrbitTorsor
import Langlands.Ngo.OrdinaryFullCount
import Langlands.Ngo.OrdinaryResultant

/-! # Integral inverse translates of a Kostant point over a geometric disc -/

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

variable {F L : Type u} [Field F] [ValuativeRel F] [Field L] [ValuativeRel L]
  [Algebra F L] [ValuativeExtension F L]

local instance : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation L) := by
  constructor
  intro x y
  change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
    ValuativeRel.valuation L (algebraMap F L x) ≤ ValuativeRel.valuation L (algebraMap F L y)
  simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]

/-- The coefficient integral orbit criterion over a valued extension whose integer
scheme is identified with a geometric disc of discriminant order at most one. -/
def KostantIntegralOrbitStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D : BasedDatum.{i,u,y}} {k : Type u} [Field k] [Algebra k ↥𝒪[F]]
    {ρ : EtaleRightTorsor (Spec (.of ↥𝒪[F])) (basedAutomorphisms D.datum D.base)}
    {A : ToralTwist (Spec.algebraMap k ↥𝒪[F]) ρ (basedAutomorphisms D.datum D.base).subtype}
    {W : A.Weyl} {c : Over.mk (Spec.algebraMap ↥𝒪[F] F) ⟶ A.base.bundle}
    {J : CameralTorus W c} {s : ReductiveLieOrbit J.group}
    {P : PinnedOrbit (A := D) A (J := J) s} (_K : KostantOrbit P)
    (_good : GoodCharacteristic k P.p.base)
    (a : Over.mk (𝟙 (Spec (.of ↥𝒪[F]))) ⟶ A.base.bundle)
    (_ha : c.left = Spec.algebraMap ↥𝒪[F] F ≫ a.left)
    (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]
    {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (e : Spec (.of (PowerSeries Ω)) ≅ Spec (.of ↥𝒪[L]))
    {r : Spec (.of (PowerSeries Ω)) ⟶ Spec (.of ↥𝒪[F])},
    e.hom ≫ Spec.algebraMap ↥𝒪[F] ↥𝒪[L] = r →
    r ≫ Spec.algebraMap k ↥𝒪[F] = Spec.algebraMap k (PowerSeries Ω) →
    (A.discDiscriminant ((Over.homMk r (Category.comp_id _) :
      Over.mk r ⟶ Over.mk (𝟙 _)) ≫ a)).order ≤ 1 → s.HasIntegralOrbit L

end Langlands.Ngo
