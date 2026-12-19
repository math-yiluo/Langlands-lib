import Langlands.Endoscopy.Weighted.RegularOrbit
import Langlands.Ngo.ToralCentralizer

/-! # Levi coordinates for a regular toral parameter -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

variable {K : Type u} [Field K] {M : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom M.X.hom] {D : BasedDatum} {S : Set D.I}

/-- Identify the entire character lattice of a split Levi with the ambient
one, and identify its roots and coroot functionals with those indexed by `S`. -/
structure LeviCoordinates (p : SplitPinning M) (D : BasedDatum) (S : Set D.I) where
  weight : D.X ≃ₗ[ℤ] characterLattice p.torus
  index : p.rootIndex ≃ S
  root (i : p.rootIndex) : weight (D.datum.root (index i)) = p.rootDatum.root i
  pairing (i : p.rootIndex) (χ : D.X) :
    p.rootDatum.toLinearMap (weight χ) (p.rootDatum.coroot i) =
      D.datum.toLinearMap χ (D.datum.coroot (index i))

namespace LeviCoordinates

variable {p : SplitPinning M} (L : LeviCoordinates p D S)

/-- Conjugate automorphisms by the lattice identification. -/
def conjugate : (D.X ≃ₗ[ℤ] D.X) →* (characterLattice p.torus ≃ₗ[ℤ] characterLattice p.torus) where
  toFun w := (L.weight.symm.trans w).trans L.weight
  map_one' := by ext x; exact L.weight.apply_symm_apply x
  map_mul' a b := by
    ext x
    change L.weight (a (b (L.weight.symm x))) = L.weight (a (L.weight.symm (L.weight (b (L.weight.symm x)))))
    rw [LinearEquiv.symm_apply_apply]

theorem conjugate_apply (w : D.X ≃ₗ[ℤ] D.X) (χ : D.X) :
    L.conjugate w (L.weight χ) = L.weight (w χ) := by
  change L.weight (w (L.weight.symm (L.weight χ))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem reflection (i : p.rootIndex) :
    L.conjugate (D.datum.reflection (L.index i)) = p.rootDatum.reflection i := by
  ext x
  obtain ⟨χ, rfl⟩ := L.weight.surjective x
  rw [conjugate_apply, RootPairing.reflection_apply, RootPairing.reflection_apply,
    map_sub, map_smul, L.root]
  exact congrArg (fun n : ℤ => L.weight χ - n • p.rootDatum.root i) (L.pairing i χ).symm

/-- The subgroup used in the ambient quotient is exactly the weight image
of the actual Levi Weyl group, in these coordinates. -/
theorem weyl_image : (leviWeyl D S).map L.conjugate =
    ((RootPairing.Equiv.weightHom p.rootDatum).domRestrict p.rootDatum.weylGroup).range := by
  rw [p.rootDatum.range_weylGroup_weightHom, leviWeyl, MonoidHom.map_closure]
  apply congrArg Subgroup.closure
  ext w
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    obtain ⟨a, ha⟩ := L.index.surjective ⟨i, hi⟩
    exact ⟨a, by rw [← L.reflection, ha]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨_, (L.index a).property, rfl⟩, L.reflection a⟩

/-- The coordinate point on the split Cartan, including the central directions. -/
def coordinates (X : ToralPoint D K) : toralAlgebra K (characterLattice p.torus) →ₐ[K] K :=
  SymmetricAlgebra.lift ((X.comp L.weight.symm.toLinearMap).liftBaseChange K)

theorem coordinates_apply (X : ToralPoint D K) (χ : D.X) :
    L.coordinates X (toralLinear K (L.weight χ)) = X χ := by
  rw [coordinates, toralLinear, SymmetricAlgebra.lift_ι_apply, LinearMap.liftBaseChange_one_tmul,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem regular {X : ToralPoint D K} (hX : ToralRegular X) (i : p.rootIndex) :
    L.coordinates X (toralLinear K (p.rootDatum.root i)) ≠ 0 := by
  rw [← L.root, coordinates_apply]
  exact hX _

theorem unit_discriminant {X : ToralPoint D K} (hX : ToralRegular X) :
    IsUnit (L.coordinates X (rootDiscriminant K p.rootDatum).val) := by
  let := Fintype.ofFinite p.rootIndex
  change IsUnit (L.coordinates X (∏ i, toralLinear K (p.rootDatum.root i)))
  rw [map_prod]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => L.regular hX i)

/-- Equality of the ambient Levi orbits is equivalent to translation of the
corresponding polynomial evaluations by the Weyl group of the split pinning. -/
theorem orbit_iff (X Y : ToralPoint D K) :
    toralOrbit S X = toralOrbit S Y ↔
      ∃ w : p.rootDatum.weylGroup,
        (L.coordinates Y).comp (toralAction K p.rootDatum w) = L.coordinates X := by
  rw [toralOrbit_eq_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hm := Subgroup.mem_map_of_mem L.conjugate hv
    rw [L.weyl_image] at hm
    obtain ⟨w, hw⟩ := hm
    change w.val.weightEquiv = L.conjugate v at hw
    refine ⟨w, toralAlgHom_ext K ?_⟩
    intro x
    obtain ⟨χ, rfl⟩ := L.weight.surjective x
    rw [AlgHom.comp_apply, toralAction_linear, coordinates_apply]
    change L.coordinates _ (toralLinear K (w.val.weightEquiv (L.weight χ))) = _
    rw [hw, conjugate_apply, coordinates_apply]
    exact congrArg X (v.symm_apply_apply χ)
  · rintro ⟨w, hw⟩
    have hm : w.val.weightEquiv ∈ (leviWeyl D S).map L.conjugate := by
      rw [L.weyl_image]
      exact ⟨w, rfl⟩
    obtain ⟨v, hv, he⟩ := hm
    refine ⟨v, hv, ?_⟩
    ext χ
    obtain ⟨x, rfl⟩ := v.surjective χ
    have hx := DFunLike.congr_fun hw (toralLinear K (L.weight x))
    rw [AlgHom.comp_apply, toralAction_linear, coordinates_apply] at hx
    change L.coordinates Y (toralLinear K (w.val.weightEquiv (L.weight x))) = X x at hx
    rw [← he, conjugate_apply, coordinates_apply] at hx
    exact (congrArg X (v.symm_apply_apply x)).trans hx.symm

theorem invariants {X Y : ToralPoint D K} (h : toralOrbit S X = toralOrbit S Y) :
    (L.coordinates Y).comp (toralInvariants K p.rootDatum).val =
      (L.coordinates X).comp (toralInvariants K p.rootDatum).val := by
  obtain ⟨w, hw⟩ := (L.orbit_iff X Y).mp h
  apply AlgHom.ext
  intro f
  have hf := DFunLike.congr_fun hw f.val
  rw [AlgHom.comp_apply, f.property w] at hf
  exact hf

end LeviCoordinates

/-- A Weyl correction acts on the left after applying the original action
on the toral Lie vector, with the same change of coefficients. -/
theorem changePoint_twist (a a' : D.X ≃ₗ[ℤ] D.X) (s : K →ₗ[ℤ] K) (X : ToralPoint D K) :
    changePoint a' s X = weylPoint (a' * a⁻¹) (changePoint a s X) := by
  have h : a' = a' * a⁻¹ * a := (inv_mul_cancel_right _ _).symm
  exact congrArg (fun b => changePoint b s X) h

theorem toralOrbit_twist {a a' : D.X ≃ₗ[ℤ] D.X} (hw : a' * a⁻¹ ∈ leviWeyl D S)
    (s : K →ₗ[ℤ] K) (X : ToralPoint D K) :
    toralOrbit S (changePoint a s X) = toralOrbit S (changePoint a' s X) :=
  toralOrbit_eq_iff.mpr ⟨_, hw, (changePoint_twist a a' s X).symm⟩

end Langlands.Endoscopy.Weighted
