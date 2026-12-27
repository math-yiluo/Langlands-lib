import Langlands.Stabilization.Geometric.UnipotentBasisSplitting
import Langlands.Stabilization.Geometric.UnipotentSphericalUnit
import Langlands.Stabilization.Geometric.UnipotentOriginalPlaces

/-! # Ordinary geometric expansions on two sections of the adelic test space -/

noncomputable section
open Langlands.Global Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}

namespace OrbitalLevis

attribute [local instance] OrbitalLevis.enumerate leviIntervals leviInitials

variable {L : OrbitalLevis A} [PartialOrder L.Index]

/-- One ordinary geometric expansion. The classes, coefficients and weighted
integrals may be given in their own enumeration and orbital normalization. -/
structure SectionExpansion (W : L.WeylOrders) {T B : WithTop L.Index → Type u}
    (a : ∀ M, B M → ℂ) (ratio : ∀ M, B M → ℂˣ)
    (J : ∀ H M, B M → T H → ℂ) (value : ∀ H, T H → ℂ) where
  Class : WithTop L.Index → Type u
  [finite : ∀ M, Fintype (Class M)]
  label : ∀ M, B M ≃ Class M
  coefficient : ∀ M, Class M → ℂ
  integral : ∀ H M, Class M → T H → ℂ
  coeff_eq : ∀ M x, coefficient M (label M x) = a M x * (ratio M x : ℂ)
  integral_eq : ∀ H M, M ≤ H → ∀ x f, J H M x f =
    (ratio M x : ℂ) * integral H M (label M x) f
  expansion : ∀ H f, value H f =
    ∑ M ∈ Iic H, W.orderAt M / W.orderAt H *
      ∑ c, coefficient M c * integral H M c f

omit [DecidableEq (Place F)] in
theorem SectionExpansion.measured {W : L.WeylOrders} {T B : WithTop L.Index → Type u}
    [∀ M, Fintype (B M)] {a : ∀ M, B M → ℂ} {ratio : ∀ M, B M → ℂˣ}
    {J : ∀ H M, B M → T H → ℂ} {value : ∀ H, T H → ℂ}
    (E : SectionExpansion W a ratio J value) (H : WithTop L.Index) (f : T H) :
    value H f = ∑ M ∈ Iic H, W.orderAt M / W.orderAt H * ∑ x, a M x * J H M x f := by
  let := E.finite
  rw [E.expansion]
  refine sum_congr rfl fun M h => congrArg (W.orderAt M / W.orderAt H * ·) ?_
  rw [← Equiv.sum_comp (E.label M)]
  refine sum_congr rfl fun x _ => ?_
  rw [E.coeff_eq, E.integral_eq H M (mem_Iic.mp h), mul_assoc]

namespace IntervalIntegrals

variable {Y : L.Level S} {P : ∀ M, UnipotentSeries.Pair (Y.atLevi M)}
    (D : IntervalIntegrals Y P)

/-- The full enlarged weighted integral before restriction to unit tensors. -/
def enlarged (H M : WithTop L.Index) (y : (P M).C) (g : (Y.atLevi H).T.space) : ℂ :=
  if h : H = M then OrbitalLift.value ((P M).Q.P.measure y) (h ▸ g)
  else if e : M < H then D.large H M e y g else 0

/-- For each ambient Levi the two sections land in a common space carrying
the unipotent distribution. Compatibility concerns the tests themselves. -/
structure Sections (W : L.WeylOrders) where
  Test : WithTop L.Index → Type u
  unip : ∀ H, Test H → ℂ
  old : ∀ H, (L.groupAt H).T.space → Test H
  large : ∀ H, (Y.atLevi H).T.space → Test H
  tensor : ∀ H f, large H ((Y.atLevi H).P.tensor f (Y.testAt D.t H)) = old H f
  original : SectionExpansion W (B := fun M => (P M).B) (fun M => (P M).P.a)
    (fun M => (P M).P.P.ratio) D.J (fun H f => unip H (old H f))
  extension : SectionExpansion W (B := fun M => (P M).C) (fun M => (P M).Q.a)
    (fun M => (P M).Q.P.ratio) D.enlarged (fun H g => unip H (large H g))

variable {D} {W : L.WeylOrders}

theorem Sections.laws {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}
    (E : D.Sections W) (R : X.HeckeRealization) (hc : ConjugacyMeasureStatement.{u})
    (ha : ∀ i, (L.levi i).M ∈ X.cases) (hy : ∀ i, (Y.sub i).atLevel ∈ X.cases)
    (hu : ∀ i, (L.levi i).M.G.FiniteLocalUnipotent)
    (ht : ∀ i, PlaceProjection.SphericalUnit (L.levi i).M.Z (S \ (L.levi i).M.V)
      (P ↑i).P.K (D.t i).val) (hs : D.BasisSplitting) : D.Laws W where
  nonzero i := R.nonzero_unit (ha i) (hy i) hc (hu i) (P ↑i) (D.t i) (ht i)
  expansions H f := by
    have h := E.extension.measured H ((Y.atLevi H).P.tensor f (Y.testAt D.t H))
    rw [E.tensor] at h
    exact (E.original.measured H f).symm.trans h
  splitting := D.splitting_iff.mp hs

end IntervalIntegrals
end OrbitalLevis

namespace CoefficientSystem.Resolved.RawFamilies

open OrbitalLevis

variable {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}
    (H : X.RawFamilies) (hl : UnipotentRawLiftsStatement.{u,v,w,r,u})
    (hf : UnipotentFactorizationStatement.{u,v,w,r,u})
    (hr : UnipotentRestrictionStatement.{u,v,w,r,u,u})

attribute [local instance] Original.order

/-- Use unit auxiliary scales at every label. The spherical unit hypothesis
is stated for the levels of the raw family before choosing its lifts. -/
def addedOfBasis (ha : A ∈ X.cases) (O : H.Original hl A) (Y : O.L.L.Level S)
    (full : X.ProductBasis Y.full) (sub : ∀ i, X.ProductBasis (Y.sub i))
    (s : ∀ i, (Y.sub i).I.Stable → ℂ)
    (D : IntervalIntegrals Y (H.pairs hl hf hr (L := O.L) ha full sub (fun _ _ => 1)))
    (E : D.Sections O.L.W) (R : X.HeckeRealization) (hc : ConjugacyMeasureStatement.{u})
    (hu : ∀ i, (O.L.L.levi i).M.G.FiniteLocalUnipotent)
    (ht : ∀ i, PlaceProjection.SphericalUnit (O.L.L.levi i).M.Z (S \ (O.L.L.levi i).M.V)
      (H.K (O.L.member i)) (D.t i).val) (hs : D.BasisSplitting) : H.Added hl hf hr ha O S where
  Y := Y
  full := full
  sub := sub
  s := s
  z := fun _ _ => 1
  integrals := D
  laws := E.laws R hc O.L.member (fun i => (sub i).member) hu (by
    intro i
    have h := ht i
    rw [← (H.selected hl (O.L.member i)).1] at h
    exact h) hs

end CoefficientSystem.Resolved.RawFamilies
end Langlands.Stabilization.Geometric
