import Langlands.Ngo.ToralTangentProof
import Langlands.GroupScheme.Torus.CocharacterDatum

/-! # Toral coordinates on the Lie algebra of a torus

For a commutative group scheme `T` over a field `k`, a tangent vector `ξ ∈ Lie(T)(k)` is a
`k[ε]`-point of `T` reducing to the identity. Every character `χ` takes on it a value
`χ(ξ) = 1 + c ε`, and `toralCoord T ξ χ = c` is the differential of `χ` at `ξ`. This file shows
that these coordinates are `k`-linear in `ξ`, additive in `χ`, natural for homomorphisms of
tori, equal to the lattice pairing on cocharacter tangents, and bijective onto
`characterLattice T →+ k` when `T` is a split torus. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.ToralCoordinates

open Langlands.GroupScheme.Lie

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- A character takes value `1 + c ε` on a tangent vector. -/
theorem characterValue_fst (ξ : lieKernel T.toGrp k) (χ : characterLattice T) :
    (characterValue χ ξ.val : DualNumber k).fst = 1 := by
  have h := CocharacterDatum.characterValue_affineMap χ (TrivSqZeroExt.fstHom k k k) ξ.val
  have h1 : affineMap T.toGrp (TrivSqZeroExt.fstHom k k k) ξ.val = 1 := ξ.property
  rw [h1, CocharacterDatum.characterValue_one] at h
  exact (congrArg Units.val h).symm

/-- The infinitesimal coefficient of a sum of characters is the sum of the coefficients. -/
theorem characterValue_add_snd (ξ : lieKernel T.toGrp k) (χ ψ : characterLattice T) :
    (characterValue (χ + ψ) ξ.val : DualNumber k).snd =
      (characterValue χ ξ.val : DualNumber k).snd + (characterValue ψ ξ.val : DualNumber k).snd := by
  have h : characterValue (χ + ψ) ξ.val = characterValue χ ξ.val * characterValue ψ ξ.val := by
    unfold characterValue
    rw [← map_mul]
    exact congrArg _ (comp_groupHom_add ξ.val χ ψ)
  rw [h, Units.val_mul, TrivSqZeroExt.snd_mul, characterValue_fst ξ χ, characterValue_fst ξ ψ]
  simp [add_comm]

/-- The infinitesimal coefficient of the zero character vanishes. -/
theorem characterValue_zero_snd (ξ : lieKernel T.toGrp k) :
    (characterValue (0 : characterLattice T) ξ.val : DualNumber k).snd = 0 := by
  have h : characterValue (0 : characterLattice T) ξ.val = 1 := by
    unfold characterValue
    rw [comp_groupHom_zero]
    exact map_one _
  rw [h]
  rfl

/-- The infinitesimal coefficients of a product of tangent vectors add. -/
theorem characterValue_mul_snd (ξ ζ : lieKernel T.toGrp k) (χ : characterLattice T) :
    (characterValue χ (ξ * ζ).val : DualNumber k).snd =
      (characterValue χ ξ.val : DualNumber k).snd + (characterValue χ ζ.val : DualNumber k).snd := by
  change (characterValue χ (ξ.val * ζ.val) : DualNumber k).snd = _
  rw [CocharacterDatum.characterValue_mul, Units.val_mul, TrivSqZeroExt.snd_mul,
    characterValue_fst ξ, characterValue_fst ζ]
  simp [add_comm]

/-- Epsilon scaling multiplies the infinitesimal coefficients. -/
theorem characterValue_scale_snd (c : k) (ξ : lieKernel T.toGrp k) (χ : characterLattice T) :
    (characterValue χ (lieKernelScale T.toGrp c ξ).val : DualNumber k).snd =
      c * (characterValue χ ξ.val : DualNumber k).snd := by
  rw [lieKernelScale_val, CocharacterDatum.characterValue_affineMap]
  exact GeneralLinear.DualNumber.epsilonScale_snd c _

/-- The coordinates of one tangent vector: the differentials of all characters at it. -/
def coord (ξ : lieKernel T.toGrp k) : characterLattice T →+ k where
  toFun χ := (characterValue χ ξ.val : DualNumber k).snd
  map_zero' := characterValue_zero_snd ξ
  map_add' χ ψ := characterValue_add_snd ξ χ ψ

variable (T) [IsAffineHom T.toGrp.X.hom]

/-- **Toral coordinates.** The `k`-linear map sending a tangent vector `ξ` of `T` to the
homomorphism `χ ↦ c`, where `χ(ξ) = 1 + c ε`. -/
def toralCoord : Additive (lieKernel T.toGrp k) →ₗ[k] (characterLattice T →+ k) where
  toFun ξ := coord ξ.toMul
  map_add' ξ ζ := AddMonoidHom.ext fun χ => characterValue_mul_snd ξ.toMul ζ.toMul χ
  map_smul' c ξ := AddMonoidHom.ext fun χ => characterValue_scale_snd c ξ.toMul χ

variable {T}

@[simp] theorem toralCoord_apply (ξ : Additive (lieKernel T.toGrp k)) (χ : characterLattice T) :
    toralCoord T ξ χ = (characterValue χ ξ.toMul.val : DualNumber k).snd := rfl

/-- On the tangent of a cocharacter, the toral coordinates are the lattice pairings. -/
theorem toralCoord_cocharacterTangent (y : cocharacterLattice T) (χ : characterLattice T) :
    toralCoord T (Additive.ofMul (cocharacterTangent y)) χ = (latticePairing T χ y : k) :=
  characterValue_cocharacterTangent_snd χ y

/-- Toral coordinates are natural for homomorphisms of tori: the coordinate of the image of
`ξ` at `χ` is the coordinate of `ξ` at the pulled back character. -/
theorem toralCoord_targetMapLinear {T' : CommGroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom T'.toGrp.X.hom] (f : T ⟶ T') (ξ : Additive (lieKernel T.toGrp k))
    (χ : characterLattice T') :
    toralCoord T' (targetMapLinear (CommGroupScheme.groupHom f) k ξ) χ =
      toralCoord T ξ (f ≫ χ) := by
  rw [toralCoord_apply, toralCoord_apply, characterValue_comp]
  rfl

/-- **Toral coordinates of a split torus.** For a split torus the toral coordinates are a
bijection. -/
theorem toralCoord_bijective (hT : IsSplitTorus T.toGrp) :
    Function.Bijective (toralCoord T) := by
  obtain ⟨e, he, -⟩ := Ngo.toralTangent k T hT
  constructor
  · rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have h : e k ξ.toMul = e k (1 : lieKernel T.toGrp k) := by
      apply Ngo.toralAlgHom_ext
      intro χ
      rw [he k ξ.toMul χ, he k 1 χ]
      have h0 := congrArg (fun U : characterLattice T →+ k => U χ) hξ
      have h1 := congrArg (fun U : characterLattice T →+ k => U χ)
        (map_zero (toralCoord T))
      exact h0.trans h1.symm
    exact Additive.toMul.injective ((e k).injective h)
  · intro U
    let x : Ngo.toralAlgebra k (characterLattice T) →ₐ[k] k :=
      SymmetricAlgebra.lift (LinearMap.liftBaseChange k U.toIntLinearMap)
    refine ⟨Additive.ofMul ((e k).symm x), AddMonoidHom.ext fun χ => ?_⟩
    have h := he k ((e k).symm x) χ
    rw [Equiv.apply_symm_apply] at h
    rw [toralCoord_apply, toMul_ofMul, ← h]
    simp [x, Ngo.toralLinear]

/-- The toral coordinates of a split torus as a linear equivalence. -/
def toralCoordEquiv (hT : IsSplitTorus T.toGrp) :
    Additive (lieKernel T.toGrp k) ≃ₗ[k] (characterLattice T →+ k) :=
  LinearEquiv.ofBijective (toralCoord T) (toralCoord_bijective hT)

@[simp] theorem toralCoordEquiv_apply (hT : IsSplitTorus T.toGrp)
    (ξ : Additive (lieKernel T.toGrp k)) : toralCoordEquiv hT ξ = toralCoord T ξ := rfl

/-- The vector with prescribed coordinates has those coordinates. -/
theorem characterValue_toralCoordEquiv_symm (hT : IsSplitTorus T.toGrp)
    (U : characterLattice T →+ k) (χ : characterLattice T) :
    (characterValue χ ((toralCoordEquiv hT).symm U).toMul.val : DualNumber k).snd = U χ := by
  have h := congrArg (fun V : characterLattice T →+ k => V χ)
    ((toralCoordEquiv hT).apply_symm_apply U)
  exact h

end Langlands.GroupScheme.ToralCoordinates
