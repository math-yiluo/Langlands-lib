import Langlands.Endoscopy.Global.AuxiliaryDualFibre
import Langlands.Endoscopy.Global.AuxiliaryCocycle

/-! # Central comparison and inertia on the distinguished components -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Geometric
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor (cocharacterMap)

set_option autoImplicit false

namespace Langlands.Endoscopy.Global.AuxiliaryDualFibre

open AuxiliaryFibreProduct Realization.QuasiSplitAuxiliary

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum}
  {R : Realization D} {z t u : ZExtension R.group.G}

set_option backward.isDefEq.respectTransparency false

/-- The Weil form of the dual group of a lift. -/
abbrev Lift.weilL (X : Lift R z) := X.L.weilPullback S.projection.toMonoidHom

/-- The inertia condition on the embedding alone. -/
def Lift.Inertia (X : Lift R z) (v : FinitePlace F) : Prop :=
  ∀ w ∈ S.weilInertia v, ∃ x : D.datum.group, x.1.2 = S.localization (.inr v) w ∧
    ∀ y ∈ X.L.dual, (X.embedding x).1.1 * y * (X.embedding x).1.1⁻¹ = y

/-- The geometric and dual comparison data before extension to K-families. -/
structure Arrow (X : Lift R u) (A : Lift R z) where
  map : u.H ⟶ z.H
  comp : map ≫ z.p = u.p
  kernelMap : u.Z ⟶ z.Z
  kernel_comp : CommGroupScheme.groupHom kernelMap ≫ z.i = u.i ≫ map
  j : A.weilL.group →* X.weilL.group
  continuous : Continuous j
  lies_over : ∀ x, (j x).1.2 = x.1.2
  dual : OnTori map X.model A.model j
  injective : Function.Injective j
  splitting : SplitMap (t := u) A X.projection j
  kernel : ∀ x, X.projection.map (j x) = (A.projection.map x).comp
    (cocharacterMap F (AlgebraicClosure F) kernelMap).toMultiplicative
  ratio : S.W → ComplexGL X.L.n
  cocycle : IsCocycle X.weilL ratio
  compare : ∀ x : D.datum.group, (X.embedding x).1.1 =
    ratio x.1.2 * (j (A.embedding x)).1.1

/-- Two comparisons with a common source, with the first lift unchanged. -/
def Refines (X : Lift R u) (A : Lift R z) (B : Lift R t) : Prop :=
  ∃ (a : Arrow X A) (b : Arrow X B), IsPullback a.map b.map z.p t.p ∧ a.ratio = 1

namespace Common

variable {A : Lift R z} {B : Lift R t} (J : Common A B)

/-- Use the first standard L-map to lift the endoscopic extension. -/
def lift : Lift R (fibre z t) where
  L := J.L
  model := J.model
  embedding := J.maps.left.comp A.embedding
  continuous := J.maps.left_continuous.comp A.continuous
  lies_over x := (J.maps.left_over _).trans (A.lies_over x)
  injective := J.maps.left_injective.comp A.injective
  dual := J.dual
  projection := J.projection

theorem inertia {v : FinitePlace F} (ha : A.Inertia v) (hb : B.Inertia v) :
    J.lift.Inertia v := by
  intro w hw
  obtain ⟨x, hx, ha'⟩ := ha w hw
  obtain ⟨y, hy, hb'⟩ := hb w hw
  refine ⟨x, hx, ?_⟩
  have h := J.maps.trivial_conjugation A.lies_over B.lies_over x y (hx.trans hy.symm)
  rw [dual_weilPullback, dual_weilPullback, dual_weilPullback] at h
  exact h ha' hb'

theorem refines : Refines J.lift A B := by
  obtain ⟨c, ⟨hc, he⟩, -⟩ :=
    J.maps.ratio A.continuous B.continuous A.lies_over B.lies_over
  let a : Arrow J.lift A := {
    map := left z t
    comp := left_comp z t
    kernelMap := CommGroupScheme.prodFst z.Z t.Z
    kernel_comp := kernel_left z t
    j := J.maps.left
    continuous := J.maps.left_continuous
    lies_over := J.maps.left_over
    dual := J.dual_left
    injective := J.maps.left_injective
    splitting := J.split_left
    kernel := J.restrict_left
    ratio := 1
    cocycle := ⟨continuous_const, fun _ => (center J.lift.weilL).one_mem,
      fun x _ w => by simp⟩
    compare := fun x => (one_mul _).symm }
  let b : Arrow J.lift B := {
    map := right z t
    comp := right_comp z t
    kernelMap := CommGroupScheme.prodSnd z.Z t.Z
    kernel_comp := kernel_right z t
    j := J.maps.right
    continuous := J.maps.right_continuous
    lies_over := J.maps.right_over
    dual := J.dual_right
    injective := J.maps.right_injective
    splitting := J.split_right
    kernel := J.restrict_right
    ratio := c
    cocycle := hc
    compare := he }
  exact ⟨a, b, AuxiliaryFibreProduct.isPullback z t, rfl⟩

end Common

variable {pair : GlobalTorusPairingFamily F S.W} {C A B : R.QuasiSplitAuxiliary}

/-- The z-extension on the distinguished component, over the realization. -/
def extensionOf (A : R.QuasiSplitAuxiliary) : ZExtension R.group.G :=
  componentExtension A.extension A.index A.imageIso R.group.reductive (A.simplyConnected A.index)

/-- The part of an attached datum used in the dual central product. -/
def liftOf (Q : Attached pair A) : Lift R (extensionOf A) where
  L := A.galoisL
  model := A.dualModel A.index
  embedding := A.lEmbedding
  continuous := A.continuous.subtype_mk _
  lies_over := A.lies_over
  injective := fun _ _ h => A.injective (congrArg Subtype.val h)
  dual := A.dual
  projection := Q.proj

variable {P : Attached pair C} {Q : Attached pair A} {U : Attached pair B}

/-- Pull back the first parameter along the first kernel projection.
The ratio on this arrow is trivial, so this is exactly the parameter
obtained by projecting the new embedding. -/
theorem Refines.parameter {X : Lift R u} (h : Refines X (liftOf Q) (liftOf U)) :
    ∃ c : S.W → DualTorus F u.Z,
      IsContinuousDualCocycle F S.projection.toMonoidHom u.Z c ∧
      ∀ x : D.datum.group, X.projection.map (X.embedding x) = c x.1.2 := by
  obtain ⟨a, _, _, ha⟩ := h
  refine ⟨_, Q.cocycle.pullback a.kernelMap, ?_⟩
  intro x
  have hx : X.embedding x = a.j ((liftOf Q).embedding x) := by
    apply Subtype.ext
    apply Prod.ext
    · rw [a.compare, ha, Pi.one_apply, one_mul]
    · exact (X.lies_over x).trans
        (((liftOf Q).lies_over x).symm.trans (a.lies_over _).symm)
  rw [hx, a.kernel]
  have he : (liftOf Q).projection.map ((liftOf Q).embedding x) = Q.parameter x.1.2 :=
    Q.factors x
  rw [he]
  rfl

/-- Retain the cocycle when passing from geometric and dual comparison data
to a morphism of attached auxiliary data. -/
def Arrow.toHom (a : Arrow (liftOf P) (liftOf Q)) : Attached.Hom P Q where
  map := a.map
  projection_comp := a.comp
  kernelMap := a.kernelMap
  kernel_comp := a.kernel_comp
  lmap := a.j
  continuous := a.continuous
  lies_over := a.lies_over
  embedding_comp x := by
    have hc := (center_weilPullback C.galoisL S.projection.toMonoidHom).le
      (a.cocycle.2.1 x.1.2)
    exact ⟨a.ratio x.1.2, hc.1, fun y hy => (hc.2 y hy).symm, a.compare x⟩
  dual := a.dual
  injective := a.injective
  splitting := a.splitting
  kernel := a.kernel
  ratio := a.ratio
  cocycle := a.cocycle
  compare := a.compare

theorem Refines.comparison (h : Refines (liftOf P) (liftOf Q) (liftOf U)) :
    Nonempty (Attached.FibreComparison P Q U) := by
  obtain ⟨a, b, hp, hr⟩ := h
  exact ⟨a.toHom, b.toHom, hp, hr⟩

end Langlands.Endoscopy.Global.AuxiliaryDualFibre
