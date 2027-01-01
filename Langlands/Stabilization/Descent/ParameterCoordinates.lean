import Langlands.Stabilization.Descent.StableParameters
import Langlands.Stabilization.TwistedElliptic.MWParameters
import Langlands.Stabilization.TwistedElliptic.CentralWeylReduction

/-! # Stable descent coordinates relative to a twisted origin -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic StableParameters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  (A : MW.Frame L) (D : TwistedInnerForm θ L)

/-- The geometric centre in the framed torus. -/
def centre : Subgroup A.T.Points := (Subgroup.center (Geom L.group)).comap A.T.incl

/-- The image of `1-θ` on the centre, viewed inside the centre. -/
def differences : Subgroup (centre A) :=
  ((centre A).subtype / A.T.twist.toMonoidHom.comp (centre A).subtype).range.comap
    (centre A).subtype

/-- Twisted origins in coordinates relative to the given geometric origin. -/
abbrev Origin := (centre A) ⧸ differences A

/-- Translation by the centre on the quotient of origins. -/
abbrev originAction : MulAction (centre A) (Origin A) :=
  MulAction.quotient (centre A) (differences A)

/-- The Weyl action on the underlying coinvariant torus. -/
def weylAction : A.T.weyl →* Equiv.Perm A.T.Target where
  toFun w := w.val.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A realization of all coordinate operations with prescribed values.
The origin and parameter actions are expressed in the chart of `D`. -/
structure Model where
  present : A.T.Points → Origin A → A.T.Target
  present_mk : ∀ t (z : centre A), present t (QuotientGroup.mk z) = A.T.conorm (t * z.val)
  onto : ∀ m, ∃ t e, present t e = m
  fibres : ∀ (t : A.T.Points) (e : Origin A) (t' : A.T.Points) (e' : Origin A), present t e = present t' e' ↔
    ∃ (z : centre A) (s : A.T.Points), t' = t * z.val * (s / A.T.twist s) ∧
      e' = (originAction A).smul z⁻¹ e
  origin : Gal F →* Equiv.Perm (Origin A)
  origin_mk : ∀ (σ : Gal F) (z : centre A), ∃ u : centre A,
    A.T.incl u.val = (D.z σ)⁻¹ * (σ • A.T.incl z.val) ∧
    origin σ (QuotientGroup.mk z) = QuotientGroup.mk u
  gal : Gal F →* MulAut A.T.weyl
  gal_apply : ∀ σ w, (gal σ w).val = A.T.gal σ * w.val * (A.T.gal σ)⁻¹
  base : Gal F →* Equiv.Perm A.T.Target
  base_apply : ∀ σ m, base σ m = (A.T.centralTwist D σ)⁻¹ * (σ • m)
  base_present : ∀ σ t e, base σ (present t e) = present (σ • t) (origin σ e)
  compatible : ∀ σ (w : A.T.weyl) m, base σ (w.val m) = (gal σ w).val (base σ m)
  finiteRoot : Finite A.T.OrbitRoot
  norm : A.T.OrbitRoot → A.T.Points →* (AlgebraicClosure F)ˣ
  norm_apply : ∀ a t, norm a t = GeometricRoot.value a.normRoot (A.T.conorm t)
  reflection : A.T.OrbitRoot → A.T.weyl
  reflects : ∀ a, A.T.Reflects a.endoPair (reflection a).val
  central : A.T.Target → Subgroup A.T.weyl
  central_iff : ∀ q m, A.T.Represents q m → ∀ w : A.T.weyl,
    w ∈ central m ↔ w.val ∈ A.localWeyl q
  generated : ∀ t e, central (present t e) = Subgroup.closure
    (reflection '' {a | (¬ a.toRoot.Long ∧ norm a t = 1) ∨ (a.toRoot.Long ∧ norm a t = -1)})
  conjugate : ∀ m (w : A.T.weyl) a, a ∈ central m → w * a * w⁻¹ ∈ central (w.val m)

/-- The presentation keeps the chart torus, centre, Weyl group, root indices
and parameter points as the underlying types in `StableParameters`. -/
def Model.coords {A : MW.Frame L} {D : TwistedInnerForm θ L} (M : Model A D) : Coordinates F where
  T := A.T.Points
  theta := A.T.twist
  Z := centre A
  E := Origin A
  centralAction := originAction A
  Mu := A.T.Target
  present := M.present
  onto := M.onto
  fibres := M.fibres
  W := A.T.weyl
  finite := A.faithful.1
  act := weylAction A
  gal := M.gal
  base := M.base
  compatible := M.compatible
  Root := A.T.OrbitRoot
  finiteRoot := M.finiteRoot
  norm := M.norm
  typeThree a := a.toRoot.Long
  reflection := M.reflection
  central := M.central
  generated := M.generated
  conjugate := M.conjugate

/-- Every common frame and twisted inner form admit these coordinates. -/
def ParameterCoordinatesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    (A : MW.Frame L) (D : TwistedInnerForm θ L), Nonempty (Model A D)

end Langlands.Stabilization.Descent.PrenormParameters
