import Langlands.Stabilization.Singular.InnerTransporter
import Langlands.Stabilization.Elliptic.FirstObstruction
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Torus specialization of the singular transporter -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Singular

open GroupScheme Global Elliptic Endoscopy Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

namespace TorusTransporter

variable (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- For a torus all diagonal points are central. -/
def toCentre : TorusAdeleQuotient F T →* AdelicCentreQuotient F T.toGrp :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    intro x hx
    exact ⟨hx, Subgroup.mem_center_iff.mpr (fun y => mul_comm y x)⟩)

/-- Map into the adelic central quotient cohomology by the identity on points. -/
def toCentreH1 : TorusAdeleH1 F T → AdelicCentreH1 F T.toGrp :=
  mapContinuousH1 (toCentre F T) (by
    intro σ x
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (geometricDiagonal F T.toGrp).range x
    rfl)

variable {F} {G : GroupScheme (Spec (CommRingCat.of F))} (r : RegularDatum F G)

/-- The preimage torus with inclusion in the derived group via the covering. -/
def RepresentsPreimage : Prop :=
  ((r.G₀.pointCentralizer r.γ₀).comap r.a.derivedInclusion).IsRepresentedBy
    (r.a.scInclusion ≫ r.a.covering)

/-- Use the same reference point, identification and derived groups as in
the strongly regular construction. -/
def datum (hr : r.IsRegularElliptic) (hi : RepresentsPreimage r) : SemisimpleDatum F G where
  J := r.G₀
  P := r.a.derived
  D := r.D
  H := r.a.torus.toGrp
  I := r.a.scTorus.toGrp
  p := r.a.derivedInclusion
  d := r.d
  j := r.a.inclusion
  i := r.a.scInclusion ≫ r.a.covering
  x := r.γ₀
  e := ⟨r.ψ, fun σ => by
    obtain ⟨h, hh⟩ := hr.2.2.2.2.2.2.2 σ
    exact ⟨h ≫ r.d.hom.hom, hh⟩⟩
  hJ := r.a.isCover.isConnectedReductive
  hG := hr.2.1
  hH := IsTorus.isConnectedReductive_of_fieldSplitting r.a.isMaximal.1
  hp := r.a.isCover.isDerivedSubgroup
  hd := hr.2.2.2.1
  hj := hr.2.2.2.2.2.1
  hi := hi
  hD := hr.2.2.2.2.1

end TorusTransporter

open TorusTransporter

/-- The coefficient map for every torus is a bijection. For a strongly regular
elliptic reference point it identifies the first obstruction classes. -/
def TorusTransporterStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F],
    (∀ T : CommGroupScheme (Spec (CommRingCat.of F)), Function.Bijective (toCentreH1 F T)) ∧
    ∀ {G : GroupScheme (Spec (CommRingCat.of F))} (r : RegularDatum F G) (hr : r.IsRegularElliptic),
      RepresentsPreimage r ∧ ∀ (hi : RepresentsPreimage r) (γA : AdelicGroupPoints F G),
        (datum r hr hi).InClass γA → ∀ y : TorusAdeleH1 F r.a.scTorus,
          r.HasFirstClass γA y ↔ (datum r hr hi).HasClass γA (toCentreH1 F r.a.scTorus y)

end Langlands.Stabilization.Singular
