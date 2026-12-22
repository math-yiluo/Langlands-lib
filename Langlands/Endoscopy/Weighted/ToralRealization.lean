import Langlands.Endoscopy.Weighted.ScalarTorusCoordinates
import Langlands.Endoscopy.Weighted.ToralCentralizers
import Langlands.GroupScheme.Lie.GaloisTowerCharacterValue
import Langlands.GroupScheme.Lie.ElementCentralizer

/-! # Linear realization of toral values in a geometric character chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme StableToralClassProof
open Nonstandard Langlands.Ngo.Nonstandard
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

namespace toralCoordinate

section Split

open Langlands.Ngo
variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}

private theorem realize (hT : IsSplitTorus T.toGrp) (X : characterLattice T →ₗ[ℤ] k) :
    ∃ t : lieKernel T.toGrp k, ∀ χ, coord t χ = X χ := by
  obtain ⟨e, he, _⟩ := toralTangent k T hT
  refine ⟨(e k).symm (SymmetricAlgebra.lift (X.liftBaseChange k)), fun χ => ?_⟩
  rw [coord, ← he k, Equiv.apply_symm_apply, toralLinear, SymmetricAlgebra.lift_ι_apply]
  exact (LinearMap.liftBaseChange_tmul (A := k) (l := X) (1 : k) χ).trans (one_smul k (X χ))

private theorem first (ξ : lieKernel T.toGrp k) (χ : characterLattice T) :
    (Lie.characterValue χ ξ.val : DualNumber k).fst = 1 := by
  have h := CocharacterDatum.characterValue_affineMap χ (TrivSqZeroExt.fstHom k k k) ξ.val
  have h1 : Lie.affineMap T.toGrp (TrivSqZeroExt.fstHom k k k) ξ.val = 1 := ξ.property
  rw [h1, CocharacterDatum.characterValue_one] at h
  exact (congrArg Units.val h).symm

private theorem mul (ξ ζ : lieKernel T.toGrp k) (χ : characterLattice T) :
    coord (ξ * ζ) χ = coord ξ χ + coord ζ χ := by
  unfold coord
  change (Lie.characterValue χ (ξ.val * ζ.val) : DualNumber k).snd = _
  rw [CocharacterDatum.characterValue_mul, Units.val_mul, TrivSqZeroExt.snd_mul,
    first ξ, first ζ]
  simp [add_comm]

private theorem scale (c : k) (ξ : lieKernel T.toGrp k) (χ : characterLattice T) :
    coord (lieKernelScale T.toGrp c ξ) χ = c * coord ξ χ := by
  unfold coord
  rw [lieKernelScale_val, CocharacterDatum.characterValue_affineMap]
  exact GeneralLinear.DualNumber.epsilonScale_snd c _

end Split

variable {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {D : BasedDatum}

local notation "Ω" => SeparableClosure F

variable (hs : IsSplitTorus
  ((CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj T).toGrp)
  (e : D.X ≃ₗ[ℤ] geometricCharacters T)

include hs in
private theorem exists_vector (X : ToralPoint D Ω) :
    ∃ t : lieKernel T.toGrp Ω, ∀ χ, toralCoordinate F Ω T t (e χ) = X χ := by
  obtain ⟨t, ht⟩ := realize hs (X.comp e.symm.toLinearMap)
  refine ⟨Lie.kernelBaseChangeEquiv F Ω T.toGrp Ω t, fun χ => ?_⟩
  rw [toralCoordinate, MulEquiv.symm_apply_apply, ht, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

variable [IsAffineHom T.toGrp.X.hom]

/-- Realize a tuple of character differentials on the original torus, with
coefficients in the separable closure. -/
def lift : ToralPoint D Ω →ₗ[Ω] Additive (lieKernel T.toGrp Ω) where
  toFun X := Additive.ofMul (Classical.choose (exists_vector hs e X))
  map_add' X Y := by
    apply Additive.toMul.injective
    apply toralCoordinate.ext F Ω T hs
    intro ψ
    obtain ⟨χ, rfl⟩ := e.surjective ψ
    change toralCoordinate F Ω T (Classical.choose (exists_vector hs e (X + Y))) (e χ) =
      toralCoordinate F Ω T (Classical.choose (exists_vector hs e X) *
        Classical.choose (exists_vector hs e Y)) (e χ)
    rw [Classical.choose_spec (exists_vector hs e (X + Y)) χ]
    unfold toralCoordinate
    rw [MulEquiv.map_mul, mul]
    exact congrArg₂ (· + ·) (Classical.choose_spec (exists_vector hs e X) χ).symm
      (Classical.choose_spec (exists_vector hs e Y) χ).symm
  map_smul' c X := by
    apply Additive.toMul.injective
    apply toralCoordinate.ext F Ω T hs
    intro ψ
    obtain ⟨χ, rfl⟩ := e.surjective ψ
    let u := Classical.choose (exists_vector hs e X)
    change toralCoordinate F Ω T (Classical.choose (exists_vector hs e (c • X))) (e χ) =
      toralCoordinate F Ω T (lieKernelScale T.toGrp c u) (e χ)
    rw [Classical.choose_spec (exists_vector hs e (c • X)) χ]
    have h : (Lie.kernelBaseChangeEquiv F Ω T.toGrp Ω).symm (lieKernelScale T.toGrp c u) =
        lieKernelScale ((CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj T).toGrp c
          ((Lie.kernelBaseChangeEquiv F Ω T.toGrp Ω).symm u) := by
      exact congrArg Additive.toMul
        ((Lie.kernelBaseChangeLinearEquiv F Ω T.toGrp Ω).symm.map_smul c (Additive.ofMul u))
    rw [toralCoordinate, h, scale]
    exact congrArg (c * ·) (Classical.choose_spec (exists_vector hs e X) χ).symm

theorem lift_apply (X : ToralPoint D Ω) (χ : D.X) :
    toralCoordinate F Ω T (lift hs e X).toMul (e χ) = X χ :=
  Classical.choose_spec (exists_vector hs e X) χ

omit [IsAffineHom T.toGrp.X.hom] in
theorem untwist (σ : Gal(Ω/F)) (t : lieKernel T.toGrp Ω) (ψ : geometricCharacters T) :
    toralCoordinate F Ω T (lieKernelMap T.toGrp σ.symm.toAlgHom t) ψ =
      σ.symm (toralCoordinate F Ω T t (characterLattice.galoisRepresentation F Ω T σ ψ)) := by
  let b := Lie.kernelBaseChangeEquiv F Ω T.toGrp Ω
  let z := b.symm t
  let z' := b.symm (lieKernelMap T.toGrp σ.symm.toAlgHom t)
  have he : lieKernelMap T.toGrp σ.symm.toAlgHom (b z) = b z' := by
    rw [show b z = t from b.apply_symm_apply t, show b z' = _ from b.apply_symm_apply _]
  have h := GaloisPointComparison.characterValue_galoisRepresentation_untwist F Ω σ T ψ
    (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of F) σ.symm.toAlgHom)
    (fun m => TrivSqZeroExt.ext (σ.symm_apply_apply m) (map_zero σ.symm))
    z.val z'.val (congrArg Subtype.val he)
  exact congrArg (fun v : (DualNumber Ω)ˣ => v.val.snd) h.symm

theorem lift_fixed (X : ToralPoint D Ω) (σ : Gal(Ω/F))
    (hx : ∀ χ, X (latticeAction e σ χ) = σ (X χ)) :
    lieKernelMap T.toGrp σ.toAlgHom (lift hs e X).toMul = (lift hs e X).toMul := by
  let t := (lift hs e X).toMul
  have h : lieKernelMap T.toGrp σ.symm.toAlgHom t = t := by
    apply toralCoordinate.ext F Ω T hs
    intro ψ
    obtain ⟨χ, rfl⟩ := e.surjective ψ
    have he : e (latticeAction e σ χ) = characterLattice.galoisRepresentation F Ω T σ (e χ) :=
      e.apply_symm_apply _
    unfold t
    rw [untwist, ← he, lift_apply, lift_apply, hx, AlgEquiv.symm_apply_apply]
  calc
    _ = lieKernelMap T.toGrp σ.toAlgHom (lieKernelMap T.toGrp σ.symm.toAlgHom t) :=
      congrArg (lieKernelMap T.toGrp σ.toAlgHom) h.symm
    _ = t := by
      rw [← lieKernelMap_comp, show σ.toAlgHom.comp σ.symm.toAlgHom = AlgHom.id F Ω from
        AlgHom.ext fun x => σ.apply_symm_apply x, lieKernelMap_id]

end toralCoordinate
end Langlands.Endoscopy.Weighted
