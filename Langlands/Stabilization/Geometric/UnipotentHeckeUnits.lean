import Langlands.Stabilization.Geometric.UnipotentLevelAgreement
import Langlands.Stabilization.Geometric.UnipotentAddedPlaces

/-! # The finite-place Hecke units in the two ordinary expansions -/

noncomputable section
open Filter Langlands.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

attribute [local instance] Component.pointTopology

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {V W S : Finset (Place F)}

namespace PlaceProjection

/-- Locally constant tests with inverse central character and compact
support modulo the center, for use on the new finite places. -/
def finiteHecke (ζ : Z.Character) (W : Finset (Place F)) : Submodule ℂ (G.Points W → ℂ) where
  carrier := {f | (∀ j (x : G.ComponentPoints W j) z,
      f ⟨j,Z.embedAt W j z * x⟩ = ((ζ.onPlaces W z : ℂ)⁻¹) * f ⟨j,x⟩) ∧
    IsLocallyConstant f ∧ ∃ C : Set (G.Points W), IsCompact C ∧
      ∀ p ∈ closure (Function.support f),
        ∃ z : Z.Points W, (⟨p.1,Z.embedAt W p.1 z * p.2⟩ : G.Points W) ∈ C}
  zero_mem' := by
    refine ⟨by simp, IsLocallyConstant.const 0, ∅, isCompact_empty, ?_⟩
    rw [Function.support_zero, closure_empty]
    exact fun _ h => h.elim
  add_mem' := by
    rintro f g ⟨ef,lf,C,hC,hf⟩ ⟨eg,lg,D,hD,hg⟩
    refine ⟨?_,lf.add lg,C ∪ D,hC.union hD,?_⟩
    · intro j x z
      rw [Pi.add_apply, ef, eg, Pi.add_apply, mul_add]
    · intro p hp
      have h := closure_mono (Function.support_add f g) hp
      rw [closure_union] at h
      rcases h with h|h
      · obtain ⟨z,hz⟩ := hf p h
        exact ⟨z,Or.inl hz⟩
      · obtain ⟨z,hz⟩ := hg p h
        exact ⟨z,Or.inr hz⟩
  smul_mem' := by
    rintro a f ⟨ef,lf,C,hC,hf⟩
    refine ⟨?_,lf.comp (a • ·),C,hC,fun p hp =>
      hf p (closure_mono (Function.support_const_smul_subset a f) hp)⟩
    intro j x z
    rw [Pi.smul_apply, ef, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem IntegralUnit.mem {ζ : Z.Character} (hv : ∀ w, Sum.inl w ∈ V)
    (hw : ∀ v : W, v.val ∉ V) (hζ : ζ.TrivialOnBoundedOutside V) :
    IntegralUnit.value ζ W ∈ finiteHecke ζ W :=
  ⟨IntegralUnit.equivariant hv hw hζ, IntegralUnit.locallyConstant hv hw hζ,
    IntegralUnit.compact_mod hv hw hζ⟩

end PlaceProjection

namespace CoefficientSystem.Resolved

open PlaceProjection OrbitalLevis

variable [DecidableEq (Place F)] {A : CoefficientCase.{u,v,w,r} F}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}

/-- Product bases and local weights on one enlargement. Fullness is
required only for the test spaces at the added places. -/
structure HeckeProducts (L : X.LeviData A) (S : Finset (Place F)) where
  ambient : A.Enlargement S
  levi : ∀ i, (L.L.levi i).M.Enlargement S
  full : X.ProductBasis ambient
  sub : ∀ i, X.ProductBasis (levi i)
  tests : finiteHecke A.ζ (S \ A.V) ≤ ambient.P.tests
  localTests : ∀ i, finiteHecke (L.L.levi i).M.ζ (S \ (L.L.levi i).M.V) ≤ (levi i).P.tests
  weight : ∀ i, (L.L.levi i).M.Z.unramifiedClasses (L.L.levi i).M.V S → ℂ
  stable : ∀ i, (levi i).I.Stable → ℂ

namespace RawFamilies

variable (H : X.RawFamilies) (ha : A ∈ X.cases) {Y : A.Enlargement S}

def unitTest (ht : finiteHecke A.ζ (S \ A.V) ≤ Y.P.tests) : Y.P.tests :=
  ⟨IntegralUnit.value A.ζ _, ht (IntegralUnit.mem A.T.arch
    (fun v => (Finset.mem_sdiff.mp v.property).2) (H.source ha).unramified)⟩

theorem unitTest_spherical (ht : finiteHecke A.ζ (S \ A.V) ≤ Y.P.tests)
    (hi : H.IntegralAt ha S) :
    SphericalUnit A.Z (S \ A.V) (H.K ha) (H.unitTest ha (Y := Y) ht).val :=
  IntegralUnit.spherical A.T.arch (fun v => (Finset.mem_sdiff.mp v.property).2)
    (H.source ha).unramified hi

variable {L : X.LeviData A} (U : HeckeProducts L S)

def heckeLevel : L.L.Level S where
  full := U.ambient
  unit := H.unitTest ha (Y := U.ambient) U.tests
  sub := U.levi
  r := U.weight

def leviTest (i : L.L.Index) : (U.levi i).P.tests :=
  H.unitTest (L.member i) (Y := U.levi i) (U.localTests i)

variable (hl : UnipotentRawLiftsStatement.{u,v,w,r,u})
    (hf : UnipotentFactorizationStatement.{u,v,w,r,u})
    (hr : UnipotentRestrictionStatement.{u,v,w,r,u,u})

attribute [local instance] Original.order

/-- The ordinary analytic inputs for products with the distinguished
unit at each Levi, before imposing any condition on the raw levels. -/
structure UnitExpansion (O : H.Original hl A) (S : Finset (Place F)) where
  products : HeckeProducts O.L S
  integrals : IntervalIntegrals (H.heckeLevel ha products)
    (H.pairs hl hf hr (L := O.L) ha (Y := H.heckeLevel ha products)
      products.full products.sub (fun _ _ => 1))
  tests : integrals.t = H.leviTest products
  sections : integrals.Sections O.L.W
  splitting : integrals.BasisSplitting

variable {H ha hl hf hr} {O : H.Original hl A}

def UnitExpansion.added (E : H.UnitExpansion ha hl hf hr O S) (M : X.HeckeRealization)
    (hc : ConjugacyMeasureStatement.{u}) (hu : ∀ i, (O.L.L.levi i).M.G.FiniteLocalUnipotent)
    (he : ∀ i, H.IntegralAt (O.L.member i) S) : H.Added hl hf hr ha O S :=
  H.addedOfBasis hl hf hr ha O (H.heckeLevel ha E.products) E.products.full E.products.sub
    E.products.stable E.integrals E.sections M hc hu (by
      intro i
      rw [E.tests]
      exact H.unitTest_spherical (O.L.member i) (Y := E.products.levi i)
        (E.products.localTests i) (he i)) E.splitting

/-- Normalize all the units on one cofinite domain. Further exceptions
in the ordinary geometric inputs may depend on the case. -/
def familyOfUnits (M : X.HeckeRealization) (hc : ConjugacyMeasureStatement.{u})
    (hu : ∀ i, (O.L.L.levi i).M.G.FiniteLocalUnipotent)
    (hp : A.G.LevelProduct (H.K ha))
    (hs : ∀ i, (O.L.L.levi i).M.G.LevelProduct (H.K (O.L.member i)))
    (h : ∀ᶠ q : FinitePlace F in cofinite,
      H.IntegralAt ha (insert (Sum.inr q) A.V) →
      (∀ i, H.IntegralAt (O.L.member i) (insert (Sum.inr q) A.V)) →
      Nonempty (H.UnitExpansion ha hl hf hr O (insert (Sum.inr q) A.V))) :
    H.AddedFamily hl hf hr ha O A.V where
  allowed q := H.IntegralAt ha (insert (Sum.inr q) A.V) ∧
    (∀ i, H.IntegralAt (O.L.member i) (insert (Sum.inr q) A.V)) ∧
    Nonempty (H.UnitExpansion ha hl hf hr O (insert (Sum.inr q) A.V))
  almost_all := by
    filter_upwards [H.almost_integral_levis ha O.L hp hs, h] with q he hq
    exact ⟨he.1,he.2,hq he.1 he.2⟩
  level _ hq := hq.2.2.some.added M hc hu hq.2.1

theorem familyOfUnits_spherical (M : X.HeckeRealization) (hc : ConjugacyMeasureStatement.{u})
    (hu : ∀ i, (O.L.L.levi i).M.G.FiniteLocalUnipotent)
    (hp : A.G.LevelProduct (H.K ha))
    (hs : ∀ i, (O.L.L.levi i).M.G.LevelProduct (H.K (O.L.member i)))
    (h : ∀ᶠ q : FinitePlace F in cofinite,
      H.IntegralAt ha (insert (Sum.inr q) A.V) →
      (∀ i, H.IntegralAt (O.L.member i) (insert (Sum.inr q) A.V)) →
      Nonempty (H.UnitExpansion ha hl hf hr O (insert (Sum.inr q) A.V)))
    (q : FinitePlace F) (hq : (familyOfUnits M hc hu hp hs h).allowed q) :
    SphericalUnit A.Z (insert (Sum.inr q) A.V \ A.V) (H.K ha)
      ((familyOfUnits M hc hu hp hs h).level q hq).Y.unit.val :=
  H.unitTest_spherical ha (Y := hq.2.2.some.products.ambient) hq.2.2.some.products.tests hq.1

end RawFamilies
end CoefficientSystem.Resolved
end Langlands.Stabilization.Geometric
