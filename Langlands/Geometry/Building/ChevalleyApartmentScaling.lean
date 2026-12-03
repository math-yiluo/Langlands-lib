import Langlands.Geometry.Building.PinnedChevalleyApartment
import Langlands.Geometry.Building.RootDepthTorusRestriction
import Langlands.GroupScheme.Examples.SU3RootRescaledJumps

/-! # Positive rescaling of the valuation on a pinned apartment -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.SU3Root
open Langlands.GroupScheme.SplitExistence.ChevalleyData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

variable {k : Type u} [Field k] {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {c : ℝ}

section Filtration

variable {φ ψ : RootFunctionFamily T G}
  (hφ : IsRootDatumValuation i φ) (hψ : IsRootDatumValuation i ψ)
  (hc : 0 < c) (hscale : ∀ a g, ψ a g = scaleTop c (φ a g))

include hc hscale in
/-- Scaling all values by a positive constant scales every depth threshold by the same constant. -/
theorem IsRootDatumValuation.filtrationSubgroup_scale (a : characterLattice T) (r : ℝ) :
    hψ.filtrationSubgroup a (c * r) = hφ.filtrationSubgroup a r := by
  ext g
  change (g ∈ rootGroupPoints i a ∧ ((c * r : ℝ) : WithTop ℝ) ≤ ψ a g) ↔
    (g ∈ rootGroupPoints i a ∧ (r : WithTop ℝ) ≤ φ a g)
  rw [hscale, ← scaleTop_coe, (scaleTop_strictMono hc).le_iff_le]

include hc hscale in
/-- Scaling and torus restriction commute at every real level, including for
upper roots that restrict to a higher multiple of the lower root. -/
theorem torusRestrictedRootDepthSubgroup_scale
    (f : S ⟶ T) (a : characterLattice S) (r : ℝ) :
    torusRestrictedRootDepthSubgroup hψ f a (c * r) =
      torusRestrictedRootDepthSubgroup hφ f a r := by
  have h (m : ℕ) : (m : ℝ) * (c * r) = c * ((m : ℝ) * r) := mul_left_comm _ _ _
  simp only [torusRestrictedRootDepthSubgroup, h, hφ.filtrationSubgroup_scale hψ hc hscale]

end Filtration

namespace KPApartmentData

variable {ω order' : kˣ → ℝ} {D : KPApartmentData i ω} {E : KPApartmentData i order'}
  (o : D.Apartment) (o' : E.Apartment) (hc : 0 < c)

/-- The affine equivalence between two normalizations of the same torus apartment,
with the chosen origins and with linear part multiplication by `c`. -/
def scaleEquiv : D.Apartment ≃ᵃ[ℝ] E.Apartment :=
  (AffineEquiv.vaddConst ℝ o).symm.trans
    ((LinearEquiv.smulOfNeZero ℝ (TranslationSpace i) c hc.ne').toAffineEquiv.trans
      (AffineEquiv.vaddConst ℝ o'))

@[simp]
theorem scaleEquiv_apply (x : D.Apartment) :
    scaleEquiv o o' hc x = (c • (x -ᵥ o)) +ᵥ o' := rfl

@[simp]
theorem scaleEquiv_origin : scaleEquiv o o' hc o = o' := by
  rw [scaleEquiv_apply, vsub_self, smul_zero, zero_vadd]

/-- When the origin values differ by the positive scale, every point and its
image under the affine equivalence have root values related by that scale. -/
theorem scaleEquiv_value (hscale : ∀ a g, o'.val a g = scaleTop c (o.val a g))
    (x : D.Apartment) (a : characterLattice T) (g : rationalPoints G) :
    (scaleEquiv o o' hc x).val a g = scaleTop c (x.val a g) := by
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (x -ᵥ o)
  have hx : x = (Submodule.Quotient.mk w : TranslationSpace i) +ᵥ o := by
    rw [hw, vsub_vadd]
  rw [scaleEquiv_apply, ← hw]
  change (((c • (rootAnnihilator i).mkQ w) +ᵥ o').val a g) = _
  rw [← map_smul]
  change (((Submodule.Quotient.mk (c • w) : TranslationSpace i) +ᵥ o').val a g) = _
  rw [val_mk_vadd, RootFunctionFamily.vadd_apply, hscale, hx,
    val_mk_vadd, RootFunctionFamily.vadd_apply, map_add, scaleTop_coe, map_smul, smul_eq_mul]

/-- The change of normalization intertwines the action of the same normalizer points. -/
theorem scaleEquiv_smul (hscale : ∀ a g, o'.val a g = scaleTop c (o.val a g))
    (n : normalizerPoints i) (x : D.Apartment) :
    scaleEquiv o o' hc (n • x) = n • scaleEquiv o o' hc x := by
  apply Apartment.ext
  ext a g
  rw [scaleEquiv_value o o' hc hscale, val_smul, val_smul,
    RootFunctionFamily.smul_apply, RootFunctionFamily.smul_apply, scaleEquiv_value o o' hc hscale]

end KPApartmentData
end Langlands.Geometry.Building

namespace Langlands.GroupScheme.SplitPinning

open Langlands.Geometry.Building

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

local instance : Mono p.inclusion.hom.hom.left := by
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  infer_instance
local instance : Module.Finite ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
local instance : Module.Free ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
local instance : p.rootDatum.IsReduced := p.isReduced

variable {C : SplitExistence.ChevalleyData p.rootDatum p.base} (M : C.ChevGroup k)
  {ω ω' : AddValuation k (WithTop ℝ)} {ν ν' : kˣ → ℝ}
  (hν : ∀ x : kˣ, ω (x : k) = (ν x : WithTop ℝ))
  (hν' : ∀ x : kˣ, ω' (x : k) = (ν' x : WithTop ℝ))
  (hvalues : 3 ≤ (Set.range ω).encard) (hvalues' : 3 ≤ (Set.range ω').encard)
  {c : ℝ} (hscale : ∀ x, ω' x = scaleTop c (ω x))

include hscale in
/-- For a fixed split pinning the two unadjusted origins for the rescaled valuations
are related by the same scale on every root value. -/
theorem chevalleyApartmentOrigin_scale (a : characterLattice p.torus) (g : rationalPoints G) :
    (p.chevalleyApartmentOrigin M ω' ν' hν' hvalues').val a g =
      scaleTop c ((p.chevalleyApartmentOrigin M ω ν hν hvalues).val a g) := by
  classical
  set o := p.chevalleyApartmentOrigin M ω ν hν hvalues
  set o' := p.chevalleyApartmentOrigin M ω' ν' hν' hvalues'
  by_cases ha : a ∈ relativeRoots p.inclusion
  · by_cases hg : g ∈ rootGroupPoints p.inclusion a
    · have ha' : a ∈ Set.range p.rootDatum.root := by
        rw [p.isRootDatum.2.1]
        exact ha
      obtain ⟨b, rfl⟩ := ha'
      obtain ⟨s, hs⟩ := (p.chevalleyRootCoordEquiv M b).surjective ⟨g, hg⟩
      have he : (p.chevalleyRootCoordEquiv M b (Multiplicative.ofAdd s.toAdd) : rationalPoints G) = g :=
        congrArg Subtype.val hs
      rw [← he, p.chevalleyApartmentOrigin_value, p.chevalleyApartmentOrigin_value, hscale]
    · rw [o'.isValuation.eq_top_of_not_mem a ha g hg, o.isValuation.eq_top_of_not_mem a ha g hg,
        scaleTop_top]
  · rw [o'.isValuation.eq_top_of_not_mem_roots a ha g, o.isValuation.eq_top_of_not_mem_roots a ha g,
      scaleTop_top]

end Langlands.GroupScheme.SplitPinning
