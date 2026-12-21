import Langlands.Stabilization.Elliptic.RegularOrbitFiniteness
import Langlands.Stabilization.Elliptic.FirstObstruction
import Langlands.Stabilization.Elliptic.KottwitzBoundary

/-! # The reference quasi-split group and regular rational classes in an inner form -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The quasi-split inner form of §9.3 and a maximal torus of the group
of integration for computing its dual centre. -/
structure RegularSetting (F : Type) [Field F] (G : GroupScheme (Spec (CommRingCat.of F))) where
  J : GroupScheme (Spec (CommRingCat.of F))
  e : InnerIdentification J G
  a : Choice F G
  quasi : IsQuasiSplit J
  reductive : IsConnectedReductive G
  sc : IsSimplyConnected a.derived

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Relative Tamagawa factor computed at a given maximal torus. -/
def groupTau (a : Choice F G) : ℚ :=
  Coefficient.tauOne (centreAction a) (centreAction_open a)

namespace RegularSetting

variable (S : RegularSetting F G) (z : StrongClass F S.J)

/-- Coordinates for the obstruction in the class `z`. -/
def datum : RegularDatum F G where
  G₀ := S.J
  a := z.rep.a
  γ₀ := z.rep.element
  ψ := S.e.ψ
  D := S.a.derived
  d := S.a.derivedInclusion

/-- Transport of the torus by a geometric conjugation composed with the twist,
with its restriction defined over the ground field. -/
def Transports (r : StrongRepresentative F G) : Prop :=
  let K := AlgebraicClosure F
  ∃ (i : z.rep.a.torus ≅ r.a.torus) (g : Lie.AffinePoints G K),
    rationalPoints.map (CommGroupScheme.groupHom i.hom) z.rep.t = r.t ∧
    ∀ t : Lie.AffinePoints z.rep.a.torus.toGrp K,
      GroupScheme.affinePointsTarget z.rep.a.torus.toGrp
        (CommGroupScheme.groupHom i.hom ≫ r.a.inclusion) (CommAlgCat.of F K) t =
      g * S.e.ψ.toFun (𝟙 _) (GroupScheme.affinePointsTarget z.rep.a.torus.toGrp
        z.rep.a.inclusion (CommAlgCat.of F K) t) * g⁻¹

end RegularSetting

/-- The stable partition as in (9.6.1), transport of the centralizers, and
compatibility with the inner form in the obstruction and the group factor. -/
def RegularInnerFormStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
    (∀ a : Choice F G, IsConnectedReductive G → IsSimplyConnected a.derived →
      ∃ S : RegularSetting F G, S.a = a) ∧
    ∀ S : RegularSetting F G,
      (∀ b : Choice F S.J, IsSimplyConnected b.derived ∧ groupTau b = groupTau S.a) ∧
      (∀ c : Choice F G, IsSimplyConnected c.derived ∧ groupTau c = groupTau S.a) ∧
      Function.Injective S.e.image ∧
      (∀ r : StrongRepresentative F G, ∃ z, S.e.image z = r.stable) ∧
      ∀ z : StrongClass F S.J, (S.datum z).IsRegularElliptic ∧
        ∀ x : SectionPoints F G, ConjClasses.mk (extendSection F G (AlgebraicClosure F) x) =
          S.e.image z → ∃ r : StrongRepresentative F G, r.element = x ∧ S.Transports z r

end Langlands.Stabilization.Elliptic
