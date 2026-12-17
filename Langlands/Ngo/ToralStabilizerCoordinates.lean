import Langlands.Ngo.ToralCentralizer
import Langlands.GroupScheme.Rational.TorusUnipotence.CoordinateGlue
import Langlands.GroupScheme.Lie.TorusCentralizer

/-! # Coordinate tests for the stabilizer at the identity -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.GroupScheme.CoordinateWeights
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace Langlands.Ngo.ToralStabilizer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) {A : Type u} [CommRing A] [Algebra k A]

local notation "C" => CharacterUnits.Coord G
local notation "actT" => AutomorphicAction.conjugation p.inclusion

theorem root_unit {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}
    (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val)) (i : p.rootIndex) :
    IsUnit (x (toralLinear k (p.rootDatum.root i))) := by
  classical
  let := Fintype.ofFinite p.rootIndex
  rw [rootDiscriminant_val, map_prod] at hu
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem
    (fun j => x (toralLinear k (p.rootDatum.root j))) (Finset.mem_univ i)) hu

theorem commute_constant {ξ : lieKernel p.torus.toGrp A} {g : Lie.AffinePoints G A}
    (hg : adjoint G A g (toralVector p ξ) = toralVector p ξ) :
    Commute (ξ.val ≫ p.inclusion.hom.hom) (Lie.constant G g) := by
  have h := congrArg (fun z : Additive (lieKernel G A) => z.toMul.val) hg
  change Lie.constant G g * (ξ.val ≫ p.inclusion.hom.hom) * (Lie.constant G g)⁻¹ =
    ξ.val ≫ p.inclusion.hom.hom at h
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

/-- A coordinate of root weight vanishes at any stabilizer point. -/
theorem root_coordinate_zero {ξ : lieKernel p.torus.toGrp A}
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}
    (hx : IsToralTangent ξ x) (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    {g : Lie.AffinePoints G A} (hg : adjoint G A g (toralVector p ξ) = toralVector p ξ)
    (i : p.rootIndex) {z : C}
    (hz : z ∈ CoordinateWeights.weightSpace actT (p.rootDatum.root i)) :
    Lie.pointCoordinates G g z = 0 := by
  have h := hz (DualNumber A) ξ.val (Lie.constant G g)
  rw [AutomorphicAction.conjugation_act, (commute_constant p hg).eq,
    mul_inv_cancel_right, Lie.constant, Lie.pointCoordinates_naturality, AlgHom.comp_apply] at h
  have hs := congrArg (fun a : DualNumber A => a.snd) h
  have u := root_unit p hu i
  rw [hx] at u
  apply u.mul_left_cancel
  simpa [TrivSqZeroExt.snd_mul, mul_comm] using hs.symm

private theorem mem_sq {χ : characterLattice p.torus} (hχ : χ ≠ 0)
    (hr : χ ∉ Set.range p.rootDatum.root) {z : C}
    (hz : z ∈ CoordinateWeights.weightSpace actT χ) : z ∈ augmentationIdeal G ^ 2 := by
  let := p.isConnectedReductive.smooth
  apply TorusUnipotence.mem_sq_of_not_mem_cotangentSupport p.isSplitTorus actT _ hz
    (TorusUnipotence.coordCounit_eq_zero actT p.isSplitTorus hχ hz)
  rw [cotangentLieSupport k G inferInstance inferInstance p.torus p.isSplitTorus actT]
  rintro ⟨X, hX, hXw, -⟩
  apply hr
  rw [p.isRootDatum.2.1]
  refine ⟨hχ, fun hbot => hX ?_⟩
  rwa [RelativeRoot.actionWeightSpace_conjugation, hbot, Submodule.mem_bot] at hXw

/-- Two points reducing to the identity agree to every order if they agree on
weight zero and on the root weights. -/
theorem difference_mem_pow (I : Ideal A) (f g : C →ₐ[k] A)
    (hf : ∀ z ∈ augmentationIdeal G, f z ∈ I) (hg : ∀ z ∈ augmentationIdeal G, g z ∈ I)
    (hzero : ∀ z ∈ CoordinateWeights.weightSpace actT 0, f z = g z)
    (hroot : ∀ i, ∀ z ∈ CoordinateWeights.weightSpace actT (p.rootDatum.root i), f z = g z)
    (n : ℕ) (z : C) : f z - g z ∈ I ^ n := by
  classical
  induction n generalizing z with
  | zero => rw [pow_zero, Ideal.one_eq_top]; trivial
  | succ n ih =>
    have hW := (coordinateWeightDecomposition k G inferInstance p.torus p.isSplitTorus actT).1
    apply Submodule.iSup_induction (CoordinateWeights.weightSpace actT)
      (motive := fun y => f y - g y ∈ I ^ (n + 1))
      (show z ∈ _ by rw [hW.submodule_iSup_eq_top]; trivial)
    · intro χ y hy
      by_cases hχ : χ = 0
      · subst χ
        rw [hzero y hy, sub_self]
        exact Ideal.zero_mem _
      by_cases hr : χ ∈ Set.range p.rootDatum.root
      · obtain ⟨i, rfl⟩ := hr
        rw [hroot i y hy, sub_self]
        exact Ideal.zero_mem _
      have hsq := mem_sq p hχ hr hy
      rw [sq] at hsq
      clear hy
      refine Submodule.mul_induction_on hsq (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · rw [map_mul, map_mul, pow_succ, show f a * f b - g a * g b =
          (f a - g a) * f b + (f b - g b) * g a by ring]
        exact Ideal.add_mem _ (Ideal.mul_mem_mul (ih a) (hf b hb))
          (Ideal.mul_mem_mul (ih b) (hg a ha))
      · rw [map_add, map_add, add_sub_add_comm]
        exact Ideal.add_mem _ ha hb
    · rw [map_zero, map_zero, sub_self]
      exact Ideal.zero_mem _
    · intro a b ha hb
      rw [map_add, map_add, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

/-- Separation in the second tensor factor, with no finiteness assumption on `A`. -/
theorem tensor_separated {D : Type u} [CommRing D] [Algebra k D] [IsDomain D]
    [IsNoetherianRing D] (I : Ideal D) (hI : I ≠ ⊤) {z : A ⊗[k] D}
    (hz : ∀ n : ℕ, z ∈ (I.map (Algebra.TensorProduct.includeRight.toRingHom :
      D →+* A ⊗[k] D)) ^ n) : z = 0 := by
  let e := Algebra.TensorProduct.comm k A D
  apply e.injective
  rw [map_zero]
  by_contra h
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero D h
  apply hf
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain I hI]
  apply (Submodule.mem_iInf _).mpr
  intro n
  have hm := Ideal.mem_map_of_mem e.toRingHom (hz n)
  rw [Ideal.map_pow, Ideal.map_map, show e.toRingHom.comp
      (Algebra.TensorProduct.includeRight.toRingHom : D →+* A ⊗[k] D) =
      algebraMap D (D ⊗[k] A) from RingHom.ext fun _ => rfl, ← Ideal.map_pow] at hm
  have hs : e z ∈ (I ^ n) • (⊤ : Submodule D (D ⊗[k] A)) := by
    rw [Ideal.smul_top_eq_map]
    exact hm
  refine Submodule.smul_induction_on hs (fun a ha b _ => ?_) (fun a b ha hb => ?_)
  · rw [map_smul, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ ha
  · rw [map_add]
    exact Ideal.add_mem _ ha hb

end Langlands.Ngo.ToralStabilizer
