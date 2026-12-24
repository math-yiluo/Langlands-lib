import Langlands.Stabilization.Geometric.UnipotentOrbitSources

/-! # Restricting Levi orbits to stable support -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

namespace LeviOrbitFamily

variable (E : LeviOrbitFamily.{u,t}) (I : E.Class → Type t)

/-- A class of Levi data together with an unrestricted stable label orbit. -/
abbrev Mark := Σ b, I b

abbrev Products := Σ m : E.Mark I, E.Product m.1

abbrev Extensions := Σ m : E.Mark I, E.Over m.1

abbrev Flags := Σ z : E.Extensions I, E.Flag ⟨z.1.1,z.2⟩

end LeviOrbitFamily

namespace CoefficientCase

attribute [local instance] OrbitalLevis.enumerate

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S}
    {L : H.Sources R K}

namespace IdentityAuxiliaries

/-- The source geometry with an arbitrary family of stable label orbits
above each class of Levi data. -/
structure SourceGeometry (X : C.Resolved) (L : H.Sources R K) where
  E : LeviOrbitFamily.{u,max u r}
  I : E.Class → Type (max u r)
  product : E.Products I ↪ R.SourceIndex
  flag : E.Flags I ↪ H.FlagIndex R K
  products : ∀ m i, StableLeviLabel.Related X (L.base.indexLabel (product ⟨m,i⟩))
    (L.base.indexLabel (product ⟨m,E.productBase m.1⟩))
  flags : ∀ z j, StableLeviLabel.Related X (L.indexLabel (flag ⟨z,j⟩))
    (L.base.indexLabel (product ⟨z.1,E.productBase z.1.1⟩))
  prime : ∀ z j, H.indexOrders R K (flag ⟨z,j⟩) = (E.pair z.1.1 z.2).prime.orders
  original : ∀ m i, R.indexOrders (product ⟨m,i⟩) = (E.inner m.1).orders
  group : ∀ z j, (H.indexWeight R K (flag ⟨z,j⟩) : ℂ) = (E.pair z.1.1 z.2).groupCoefficient
  levi : ∀ m g i, R.indexWeight (product ⟨m,i⟩) = (E.pair m.1 g).leviCoefficient

namespace SourceGeometry

variable (D : SourceGeometry X L)

def Active (m : D.E.Mark D.I) : Prop :=
  (L.base.indexLabel (D.product ⟨m,D.E.productBase m.1⟩)).coeff ≠ 0

/-- The actual product sum bounds the number of contributing label orbits. -/
def representative : {m // D.Active m} ↪ R.Q.Term where
  toFun m := L.base.realize (D.product ⟨m.val,D.E.productBase m.val.1⟩) m.property
  inj' _ _ he := Subtype.ext (congrArg Sigma.fst (D.product.injective (L.base.realize_injective he)))

def activeFamily : LeviOrbitFamily.{u,max u r} where
  Class := {m // D.Active m}
  finite := Fintype.ofInjective D.representative D.representative.injective
  Label m := D.E.Label m.val.1
  label m := D.E.label m.val.1
  Over m := D.E.Over m.val.1
  overFinite m := D.E.overFinite m.val.1
  inner m := D.E.inner m.val.1
  ambient m := D.E.ambient m.val.1
  relative m := D.E.relative m.val.1
  pair m := D.E.pair m.val.1
  common m := D.E.common m.val.1

open Function.Embedding in
def productsInclusion : (Σ m, D.activeFamily.Product m) ↪ D.E.Products D.I :=
  sigmaMap (subtype D.Active) fun _ => Function.Embedding.refl _

open Function.Embedding in
def extensionsInclusion : D.activeFamily.Extension ↪ D.E.Extensions D.I :=
  sigmaMap (subtype D.Active) fun _ => Function.Embedding.refl _

open Function.Embedding in
def flagsInclusion : (Σ z, D.activeFamily.Flag z) ↪ D.E.Flags D.I :=
  sigmaMap D.extensionsInclusion fun _ => Function.Embedding.refl _

/-- Restrict the two parametrizations to the same finite set. -/
def sources : OrbitSources X L where
  E := D.activeFamily
  product := D.productsInclusion.trans D.product
  flag := D.flagsInclusion.trans D.flag
  nonzero m := m.property
  products m := D.products m.val
  flags z := D.flags (D.extensionsInclusion z)
  prime z := D.prime (D.extensionsInclusion z)
  original m := D.original m.val
  group z := D.group (D.extensionsInclusion z)
  levi m := D.levi m.val

variable (hrec : CoefficientRecursionStatement.{u,v,w,r})

/-- A product occurrence with a stable source is omitted exactly when
its index is outside the unrestricted geometric parametrization. -/
theorem omitted_product (a : R.SourceIndex) (ha : (L.base.indexLabel a).coeff ≠ 0) :
    (D.sources.orbits hrec).orbit (L.base.realize a ha) = none ↔ a ∉ Set.range D.product := by
  change FlagOrbits.index (D.sources.terms hrec) _ = none ↔ _
  rw [FlagOrbits.index_eq_none]
  apply not_congr
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨D.productsInclusion i, L.base.realize_injective hi⟩
  · rintro ⟨⟨m,i⟩,rfl⟩
    have hm : D.Active m := ((D.products m i).coeff_eq X hrec).symm.trans_ne ha
    exact ⟨⟨⟨m,hm⟩,i⟩,rfl⟩

/-- The flag enumeration uses the same restriction on label orbits
for every extension. -/
theorem omitted_flag (a : H.FlagIndex R K) (ha : (L.indexLabel a).coeff ≠ 0) :
    (D.sources.orbits hrec).flag (L.realizeFlag a ha) = none ↔ a ∉ Set.range D.flag := by
  change FlagOrbits.index (D.sources.lifts hrec) _ = none ↔ _
  rw [FlagOrbits.index_eq_none]
  apply not_congr
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨D.flagsInclusion i, L.flag_injective hi⟩
  · rintro ⟨⟨⟨m,g⟩,i⟩,rfl⟩
    have hm : D.Active m := ((D.flags ⟨m,g⟩ i).coeff_eq X hrec).symm.trans_ne ha
    exact ⟨⟨⟨⟨m,hm⟩,g⟩,i⟩,rfl⟩

end SourceGeometry

theorem Sources.exists_flagIndex (L : H.Sources R K) (h : ∀ x, R.Q.StableSource x)
    (hk : ∀ e x, (K e).Q.StableSource x) (y : H.Flag R K) :
    ∃ a hn, L.realizeFlag a hn = y := by
  have residual {B : CoefficientCase.{u,v,w,r} F} {b : B.ζ.Part B.V}
      {T : StableLevel B b S} (M : T.Sources) (ht : ∀ x, T.Q.StableSource x) (x : T.Dist) :
      ∃ a hn, M.realizeResidual a hn = x := by
    obtain ⟨⟨i,hi⟩,he⟩ := (M.equiv ht).surjective x.val
    change M.realize i hi = x.val at he
    have hd : T.Q.Distinguished (M.realize i hi) := he.symm ▸ x.property
    exact ⟨⟨i,(M.distinguished i hi).mp hd⟩,hi,Subtype.ext he⟩
  rcases y with ⟨e,x⟩ | ⟨x,hq⟩
  · obtain ⟨a,hn,rfl⟩ := residual (L.aux e) (hk e) x
    exact ⟨.inl ⟨e,a⟩,hn,rfl⟩
  · obtain ⟨a,hn,rfl⟩ := residual L.base h x
    exact ⟨.inr ⟨a,hq⟩,hn,rfl⟩

end IdentityAuxiliaries
end CoefficientCase
end Langlands.Stabilization.Geometric
